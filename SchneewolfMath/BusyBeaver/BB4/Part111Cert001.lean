import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part111
noncomputable def c150M : Machine 4 := unpackMachine4 843433277
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccc00e33cbcf20ccc03203370cd030403030c3c0cc307032
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 843433337
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe0ccc0cd00c8cf23033c0c00c0c3000300c1
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 843433377
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80c100c0c30f0330c1
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccfc0ef3c800e3038333
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 843433457
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10337c0100c0c30f0f00c1
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccc00ec0c8cf2f3c8333
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 843433537
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c0c300fc0cfc
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300380ce0f38cf20f040cd00c8ff2
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 843433577
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203370cd00c80c100c0c30f0f30c1
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccfcce003b00e3338333
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 2187433217
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3307cc103340c100c303030c30c1
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf333003b00e0cccf33
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 3467433217
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccc03203370cd030403030c3001c30400e
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 4747433217
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccf032c334032c30403030c00c1033400e
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 9867433217
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc0f003833333ccc0d033400100c0c300304032
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 11147433217
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xec334032c0cb0c100c0c3003040cd
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf33f038333cccff33
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 16267433217
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cdc3340c100c0c30f0070c1
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf330038333cccff33
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 23947433217
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ec334032003b0c100c0c3003040cd
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf33f338333cccff33
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 1035433237
noncomputable def c163tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc0ff0c3c0cf00fc33303cc0c3000c30300cc00f0
noncomputable def c163tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc3f330cc33303cccc30f0cc030c0c0c300cc
noncomputable def c163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c163tll c163tlr
noncomputable def c163trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc80f20f373cd00c8fc103343c1c304cc1cf070cd
noncomputable def c163trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc3cecf38333cc380ce003b00e0c3b0ce
noncomputable def c163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c163trl c163trr
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c163t⟩
theorem c163tll_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tll.values = true := by
  decide +kernel
theorem c163tlr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tlr.values = true := by
  decide +kernel
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c163tll c163tlr (by decide +kernel) c163tll_closed c163tlr_closed
theorem c163trl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163trl.values = true := by
  decide +kernel
theorem c163trr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163trr.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c163trl c163trr (by decide +kernel) c163trl_closed c163trr_closed
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 1035433257
noncomputable def c164tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330ff03030f0c03c30f000c0c303cc0cf0
noncomputable def c164tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0373c13f0400d03070c13f33001cc043c1
noncomputable def c164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c164tll c164tlr
noncomputable def c164trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3833203c83f20f373cdcc340cdc334032
noncomputable def c164trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf333cf38033033b0ce0f3b033
noncomputable def c164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c164trl c164trr
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c164t⟩
theorem c164tll_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tll.values = true := by
  decide +kernel
theorem c164tlr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tlr.values = true := by
  decide +kernel
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c164tll c164tlr (by decide +kernel) c164tll_closed c164tlr_closed
theorem c164trl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164trl.values = true := by
  decide +kernel
theorem c164trr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164trr.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c164trl c164trr (by decide +kernel) c164trl_closed c164trr_closed
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 1035433277
noncomputable def c165tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330ff03030f0c03c30f000c0c303cc0cf0
noncomputable def c165tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdcf04fc103370c13330fcc03043c1
noncomputable def c165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c165tll c165tlr
noncomputable def c165trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3b0f20fcb3f20ccb332cf34032c0c80f2
noncomputable def c165trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cf38333cccf0ce0c3b30e03383ce
noncomputable def c165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c165trl c165trr
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c165t⟩
theorem c165tll_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tll.values = true := by
  decide +kernel
theorem c165tlr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tlr.values = true := by
  decide +kernel
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c165tll c165tlr (by decide +kernel) c165tll_closed c165tlr_closed
theorem c165trl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165trl.values = true := by
  decide +kernel
theorem c165trr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165trr.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c165trl c165trr (by decide +kernel) c165trl_closed c165trr_closed
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 1099433237
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc0ff0c3c0cf00fc33303cc0c3000c30300cc00f0
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc3f330cc33303cccc30f0cc030c0c0c300cc
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c166tll c166tlr
noncomputable def c166trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc80f20f373cd00c8fc103343c1c304cc1cf070cd
noncomputable def c166trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc3cecf38333cc380ce003b00e0c3b0ce
noncomputable def c166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c166trl c166trr
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166trl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166trl.values = true := by
  decide +kernel
theorem c166trr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166trr.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c166trl c166trr (by decide +kernel) c166trl_closed c166trr_closed
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 1099433257
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc373c1c0370c1c0073010304cc1
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c167tll c167tlr
noncomputable def c167trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x380f20fc8032c3343cdcf34332
noncomputable def c167trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccc3ce0c3b30e0338c33
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167trl.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167trr.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 1099433277
noncomputable def c168tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c168tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83cdcf340cd03070c133070cd
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c168tll c168tlr
noncomputable def c168trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03b3f2003b0f20ccb33203c83f2
noncomputable def c168trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccc3cecc380cec33b3ce
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c168t⟩
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tll.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tlr.values = true := by
  decide +kernel
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168trl.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168trr.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 1099433297
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33700cdc3304ccc10f30700c10c304300c000c03030003040cc1
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cccc33330c38c03300cccc00e00c3b00f2c00c800f20003b030e
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 1163433237
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304cc13f303cccf300c1c333f0c033330cf03030c3c30ccc
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c170tll c170tlr
noncomputable def c170trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf203c80320ccb0f20f340cdc334fc10f073c1ff073cd
noncomputable def c170trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330ccc3cecf3b33333380cec33830e003b00ecc3bcce
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170trl.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170trr.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 1163433257
noncomputable def c171tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f33c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c171tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf340cdc3343cdcf0700dcc040c1c30730d
noncomputable def c171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c171tll c171tlr
noncomputable def c171trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3800ec03830e33cbcf20cc80f2c3c83f2
noncomputable def c171trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf330f38c33c338ccef33bc33
noncomputable def c171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c171trl c171trr
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c171t⟩
theorem c171tll_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tll.values = true := by
  decide +kernel
theorem c171tlr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tlr.values = true := by
  decide +kernel
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c171tll c171tlr (by decide +kernel) c171tll_closed c171tlr_closed
theorem c171trl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171trl.values = true := by
  decide +kernel
theorem c171trr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171trr.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c171trl c171trr (by decide +kernel) c171trl_closed c171trr_closed
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 1163433277
noncomputable def c172tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c172tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332cf34032c0cb0cd03070c103343cd
noncomputable def c172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c172tll c172tlr
noncomputable def c172trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3800ec03830ef3c83f203cb0f233cb3f2
noncomputable def c172trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccc3cec338ccef33b3ce
noncomputable def c172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c172trl c172trr
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c172t⟩
theorem c172tll_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tll.values = true := by
  decide +kernel
theorem c172tlr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tlr.values = true := by
  decide +kernel
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c172tll c172tlr (by decide +kernel) c172tll_closed c172tlr_closed
theorem c172trl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172trl.values = true := by
  decide +kernel
theorem c172trr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172trr.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c172trl c172trr (by decide +kernel) c172trl_closed c172trr_closed
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 1163433457
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcdc033700c13c307f0c1cccf3f33c000c030300ccf000c1
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30333f0ccc000ef00380333f33c8fcf2c00c80cf2c33cbfcf2
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 1163433497
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c8ccf2f33c80cf2c03340032c33cb00c1fccf000c1cccf000300c0c0333c3ccf000cd
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cfc3333c3cf0333fcf38033330ccf33cef033833cec0038fcf2ff3c8000e30338f3ce
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 6155473217
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc103f70c10f073c1c3c0cf000c0c3003c00c1
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f333c033c0cf00f00380ce0ff73fd00cb0ce
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 12555473217
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f00380ce00cc3c103f40f000c0c300304032
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 20491473297
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f00c800e03380c10f040f000c0c3003300fd
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 24459473217
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00383c330fc0fd00c0c300304032
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 24523473217
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0ce0f0cc3f03f403200c0c30030400e
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 25099473217
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ffd00c80fd00c0c300304cfd
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 25163473217
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ec3f4032003b0c100c0c3003040fd
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fcff3f3383f3cfcfff3
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 25355473217
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc3ce00380ce0fcc3c103f43f000c0c300304032
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 25419473217
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff03383ce0fcc0fd00c80c100c0c300f0400e
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 11489217
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3803200380ce03043c100c0c300fc00fd
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 11497217
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33803200383c100c0c3003040fd
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 1291505297
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc800ecfc80320fc8ff203f40c1c304ccc00c0c30f3330fd
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 2571505297
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2003b3f200c83f23fc80fd03070c1f33003030c0ccc00070fd
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 3851505297
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc800ecfc80320fc8ff203f40c1c304ccc00c0c30f3330fd
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 7691505297
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00c83f200380c100c0c3033300fd
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 8971505297
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf0040c1c307ccc00c0c303330c01
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff2003b3f200cb0320fc8ff2
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 10251505297
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3b00f0038c320fc80ce33f40c103f7c3000c0c303330032
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 14091505297
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fffc800ecfc80320fc8ff203f40c1c304ccc00c0c30f3330fd
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 15371505297
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c307ccc00c0c303330c01
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff2003b3f200cb0320fc8ff2
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 16651505297
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403203f70fd33f7ccc0307c3000c0c3033330c1
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3b03f0f3b3ce3f3800e0338ff20fcb3f2ffcb0ce
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 20491505297
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0fc83fd00c800e0304ccc3f30cf000c0c303fc00fd
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 21771505297
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc304cc1f307ccc00c0c3033300c1
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc00ec038ff200c83f2cfcbff2
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 1291505497
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c13304cfc00c303030c3cfc
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffc800ec03b3f2c3f40320fc8ff2
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 2571505497
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fff2003b3f200c83f23fc80fd03070c1f3f003030c0cfcc0070fd
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 3851505497
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fff2003b3f2c0c83f23fcb0fdc3040fdf3f003030c0cfc0304032
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 8971505497
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcef03c0320fc800e0304c3d00c0c3033f00fd
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 10251505497
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040fdc3f7cfc00c0c3033f00c1
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc0ef03bff20fcb3f23fc800e
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 14091505497
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403203f70fd33f7cfc0307c3000c0c3033f30c1
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef0fc3cecf38fce00380cecfc8ff2ffcb0ce
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 15371505497
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c307cfc00c0c3033f3c01
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffff2003b3f200cb0320fc8ff2
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 16651505497
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403203f70fd33f7cfc0307c3000c0c3033f30c1
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc3f0f3b3ce3f3800e0338ff20fcb3f2ffcb0ce
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 20491505497
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00c83f200380c100c0c3033f00fd
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 21771505497
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3bc3f0fc800e03380fd33f4cfc00c0c300304032
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 23051505497
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040fdc3f7cfc00c0c3033f00c1
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcccef33800ecfc8ff2ffcb00e
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 75513237
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f403200380cc00c0c3000300c1
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 75513257
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303f40320038001030400c00c0c30033003d
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 75513277
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c03200380c100c0c3003300fd
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 75513397
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3c300c800e03380c10f040f000c0c3003300fd
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 75513477
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c30038032c0c8c0e03f40c1c3040fc00c0c30c3f30fd
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 203513217
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c00e03380fd00c0c300304032
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 2827513217
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00380c30f0c03d03f400100c0c300304032
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 4107513217
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e0f0c0fd00c0c300304032
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 15627513217
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c800e0f0cc3d00c0c3003040fd
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 16907513217
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3f0c0ff0f0c00e303b3c300c80fdc3f40c100c0c30c307032
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 20747513217
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3ce00380ce0f0c3c103f43f000c0c300304032
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 22027513217
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e03383c30f040fd00c0c300304032
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 395513237
noncomputable def c220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc0ff0c3c0cf00fc33303cc0c3000c30300cc00f0
noncomputable def c220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc3f330cc33303cccc30f0cc030c0c0c300cc
noncomputable def c220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c220tll c220tlr
noncomputable def c220trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc80f20ff73fd00c8fc103f43c1c304cc1cf070fd
noncomputable def c220trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c3cecf383c3cc380ce003b00e0c3b0ce
noncomputable def c220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c220trl c220trr
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c220t⟩
theorem c220tll_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tll.values = true := by
  decide +kernel
theorem c220tlr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlr.values = true := by
  decide +kernel
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c220tll c220tlr (by decide +kernel) c220tll_closed c220tlr_closed
theorem c220trl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trl.values = true := by
  decide +kernel
theorem c220trr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trr.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c220trl c220trr (by decide +kernel) c220trl_closed c220trr_closed
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 395513257
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc30ff0303030cccc0f3000c0c300cc0cf0
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f073013330fccc0040c1
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c221tll c221tlr
noncomputable def c221trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f200c833203c83fdccf40fdc3f73fd
noncomputable def c221trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0cec03830ecc383ce
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trl.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trr.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 395513277
noncomputable def c222tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c33c0ff0303333000c0c300cc0f30
noncomputable def c222tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd33040fdc3f40c13c30ccc3f330c1
noncomputable def c222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c222tll c222tlr
noncomputable def c222trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xec3c83f2cfcb33200cb0320cc80f2
noncomputable def c222trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cf383c3cf0f0ce0c3b30e03383ce
noncomputable def c222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c222trl c222trr
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c222t⟩
theorem c222tll_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tll.values = true := by
  decide +kernel
theorem c222tlr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tlr.values = true := by
  decide +kernel
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c222tll c222tlr (by decide +kernel) c222tll_closed c222tlr_closed
theorem c222trl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trl.values = true := by
  decide +kernel
theorem c222trr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trr.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c222trl c222trr (by decide +kernel) c222trl_closed c222trr_closed
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 395513477
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330400fd0c3f3f0fc003043f3c3fcf33030000c0303003cc3ff3c
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf0ff3c3fc0380f0e00f0ff3f20003803f2000cbc0323cfc8f00e
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 5 3 2 0x3f3c3f00), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 459513237
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c1cc04fcc0c04f010f330cc3330f0c0c3330c03333cc
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c83f20ccb3fd00c80f2c3f733d03f4fc10f073c10cf43fd
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3330c0c3c30c3c30f380cec33830e003b00ecc3b3ce
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 459513257
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333dcf0703d0cf40c10c073013c070c1
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fc8032c3f43fdcff4332
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c30c380ce0f3b0c3
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 459513277
noncomputable def c226tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c226tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0fd0ff73fd0cf733d3c040c1c3040fd
noncomputable def c226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c226tll c226tlr
noncomputable def c226trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3800ec03830ec3c83f20ccb33203cb3f2
noncomputable def c226trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c3c3383cecf3b0c3
noncomputable def c226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c226trl c226trr
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c226t⟩
theorem c226tll_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tll.values = true := by
  decide +kernel
theorem c226tlr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tlr.values = true := by
  decide +kernel
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c226tll c226tlr (by decide +kernel) c226tll_closed c226tlr_closed
theorem c226trl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trl.values = true := by
  decide +kernel
theorem c226trr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trr.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c226trl c226trr (by decide +kernel) c226trl_closed c226trr_closed
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 715513237
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3003b0fd00c83f3c307ccc030700c00c0c3033300fd
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 715513257
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc0040c1c304ccc00c0c30f033ccc
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c3f4032003bcf3
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 715513277
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c03803200383f303f40c1c304ccc00c0c30f3330fd
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 715513477
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfc0ec0c800e0fcf0fdc3040fdf3f003030c0cfc0304032
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 4619513217
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00e03383f303f4cfd00c0c300304032
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 5899513217
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0fd33f7cfd03070c100c0c3030040fd
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf0f3f3cf3fcc00f00cc3f3cfcc0cf
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 12299513217
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30338000ec003b30fdc03f430fd000cbf3c1ccf04f3c1c030400300c0c000c10cf0400fd
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f3f03cf30f3fc3f3c0fccc3f300f3fff33cfcccff33f3ccc0f33c3ccccf330fccc03f3
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 17419513217
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x38cfdf3f4032c3040fd00c0c3003070fd
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffcfccff3333bcce0fcfff3
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 18699513217
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c800e33f7cfd00cb0c103f7c0100c0c3003070fd
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 21259513217
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff033803200383ce33f43c103f43f000c0c300304ffd
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 22539513217
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30ffc0ce00c800e0f380fd33f40c100c0c300f04ffd
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 843513217
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f33b00e33383f300c80fdc3f40c100c0c30c30400e
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 3467513217
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c0f40fdc3f40c100c0c30c0070c1
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 4747513217
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfffccccfcfcf00e0fccff300c80fdc3f40c100c0c30c30400e
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 16267513217
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00c800e0fcfc3d00c0c3003040fd
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 17547513217
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffff333ff3f3f0383f33fcf032c3f4032c30403030c00c103f400e
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 23947513217
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0ce0f383f303f403200c0c30030400e
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 1035513217
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0fcc03200380ce03043c100c0c300fc00fd
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 1099513217
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc00e03383ce0f040fd00c0c300304032
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 1163513237
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f70c103f7fcccf30fcc0307cccc330cccc03003030c000c03303cc
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3ff3b3ce3f383f3c33800e0338ff20fcb3f2ffc83ce
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 1163513257
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f4fcc00c0c3033300c1
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc0ce00c83f200383ce
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 1163513277
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfcb0fdc3040fd00c8fccff30ccc00c0c30f3300c1
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f33f3bfcecfcf0ce0f3b00effc800e033b3ce
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 1163513477
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f200c80fdc3f70320304ffcfff0cfc00c0c30f3f30c1
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccfceff3b3f30f3b0cef33bc0e003b00e033b3ce
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 395913437
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c03f300c3c03c30000c03030030c03330
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333400c100334033c0ffc0003c030f00f3c
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c000e03038033203f340032030c80f32
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c3cc30cf0c3f0300c0c330303c0c30c3
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 395969437
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38c0300c800e03380c10f043f000c0c3000f00fd
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 395977437
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03200380ce03043c100c0c3000f00fd
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 395841537
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0300c800e03380c100c00f000f03c1
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 4235841597
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c8ccf2003c80032300c8c0f200304033c30cf0003c000c00330300f00cc1
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300f0f30f3cc3cc03c30c3cc30f300300c3830030030c0cc3
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 17035841597
noncomputable def c255tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0f03cfc0f0c03c000c00330000f3c03c
noncomputable def c255tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc800c103304f33cf0cf0333ccccf3f33c
noncomputable def c255tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c255tlll c255tllr
noncomputable def c255tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc38f00efc03bfcf2f33c8fcf2000380cf23c3cbf0f2303c8f032fc0c800f2f03c8ccf2
noncomputable def c255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c255tll c255tlr
noncomputable def c255trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff30f3cc33f30c0cc33c30ff0c30f30c30c3fc00c00c30c00f330e3cc3bf30ecc00f30c3
noncomputable def c255trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3ff3cff3f3ffccff033fcccff0f3fcf0ff0c3ff30ffcccff303ffc0fc333ffccfff0ff
noncomputable def c255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c255trl c255trr
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c255t⟩
theorem c255tlll_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tlll.values = true := by
  decide +kernel
theorem c255tllr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tllr.values = true := by
  decide +kernel
theorem c255tll_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c255tlll c255tllr (by decide +kernel) c255tlll_closed c255tllr_closed
theorem c255tlr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tlr.values = true := by
  decide +kernel
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c255tll c255tlr (by decide +kernel) c255tll_closed c255tlr_closed
theorem c255trl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trl.values = true := by
  decide +kernel
theorem c255trr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trr.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c255trl c255trr (by decide +kernel) c255trl_closed c255trr_closed
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 2) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 18315841597
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf200380c100c833230f033c00c033000f0f3c
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc330fcf3ffc0c0c3300fc033c0ccc3
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 459929537
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38c0300380fd00c80ce0f040fc03043f000c0c3030f003d
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 459969217
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0300c800e03383c100c00f0030403d
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 14539985217
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc3f00380ce0f38cfd00c80c100c3c3000f40f2
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 1739993217
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333dc0f433d3f070c1330403d3c04301cc0733000c3030c3c00c1
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f330cc0f030cc033c0f0c3cc3b00e0c3b0f20cc80f2003b0ce
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 14667969217
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f00380ce0f383c103f43f000c0c300304032
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 14667977217
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e0338c030f040fd00c0c300304032
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 21067841217
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00380ce300c3c100c00f00304032
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 715849537
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0ce0f3803233343cd00380c103f03fc0fc0030f0c0cf0c0f03c1
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 21195873217
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03f03fc3ce00380ce30cc3cd0f04ccd0fc0030f0c0cf00304032
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 715889237
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce30ccccd00c800e0c300c100c3c3003c03c1
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 715889257
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200380c100c3c300c30ccd
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 715889337
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff000030f0f03f3c0f3f03f0c0f330000c0f030030c0ff30
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc30f30c03c303f0c3f030030c3c0300c0c0f030330c
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3200cc833cd0ff3400320030430cd3f330f3cc3ff303ccd
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc30f30f3cc33f30f0cc3333000380c0e0c0cc3f33
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 715889357
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f3000383033000c8300d0c334033203004030c00004000c000c0f0303c03000c1
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 2) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 715889377
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304030c03c30f3f0000c0f0303c3c0fff0
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc30330cccc0c320cf343fcd000c8000e
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 715889457
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c33333403200380c1c30433c00c3c30ccf0cc1
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 715889497
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3003bccd00c8c330304f3cfcf3c3c00c3c300cf0ccd
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 715897237
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c307cc010030700c13c0300c01000c3c0303c0c30c01
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc000ef00383033c00c80332c0c3430cd000cb0332
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 715897257
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c1c3007cc0100307c001000c0f0303c0300c01
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3c0cc8000e0c0cf0032c0c3430cd000c80332
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 715897277
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd00304030df0c340c01000c0f0303c030fc01
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f30c0cf30330c3cfc332000cbc03200cc8000e
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 715897337
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc30f300cc830cd000c8000e00304f00c03004000c000c0f0300c030030d
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 715897357
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f3000383033000c8030d0c3340332000340c0100304f00c000c0f03000004300d
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 715897377
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc33400c100c34c30d030043c01000c0f0303c0333c01
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cc3033cc0cc30f300038300e300c8033230ccb300e
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 715897437
noncomputable def c279tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff303ccc3f3303fcc0fc30000c0f030fc0c3fc30
noncomputable def c279tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03c3ffc3fff03c0f0f3f0fc3c0fcf0ff3c3f3f0
noncomputable def c279tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c279tlll c279tllr
noncomputable def c279tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcfc3c3f3f0fc3f3f0ff3cff0f0f33cfccf3ff3c
noncomputable def c279tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00d00304000d0c0340001fcff0fffcffff00c01
noncomputable def c279tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c279tlrl c279tlrr
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64572) c279tll c279tlr
noncomputable def c279trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0d0cc34f30dfcc37fc0d030343c0d3f034030d
noncomputable def c279trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd0f334fccdff334f0cd3fc37ff0d0c337f0cd
noncomputable def c279trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c279trll c279trlr
noncomputable def c279trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xe030c8033203ccbffcdfcf343fcd3ff340032
noncomputable def c279trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc3cf30cfcc3f330c0cc3c330cccc30f3
noncomputable def c279trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c279trrl c279trrr
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c279t⟩
theorem c279tlll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlll.values = true := by
  decide +kernel
theorem c279tllr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tllr.values = true := by
  decide +kernel
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c279tlll c279tllr (by decide +kernel) c279tlll_closed c279tllr_closed
theorem c279tlrl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlrl.values = true := by
  decide +kernel
theorem c279tlrr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlrr.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c279tlrl c279tlrr (by decide +kernel) c279tlrl_closed c279tlrr_closed
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64572) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trll.values = true := by
  decide +kernel
theorem c279trlr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trlr.values = true := by
  decide +kernel
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c279trll c279trlr (by decide +kernel) c279trll_closed c279trlr_closed
theorem c279trrl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trrl.values = true := by
  decide +kernel
theorem c279trrr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trrr.values = true := by
  decide +kernel
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c279trrl c279trrr (by decide +kernel) c279trrl_closed c279trrr_closed
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 715897457
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c37fc0100304030dfc0040c01000c0f0303c0f0fc01
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cc3033cc0cc30f300ccbc332cc3340032f00c8000e
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 715897477
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x215bbb985cc856e3e6173175bbb985cc856f3e626e215bbb989b85d6f3e626e175b8f985cc856e3e626e355b800058c5d6e3e626e187480001800000000060167480001805d6e000163175bbb989b8
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x355bcf9872d5d6f3e61cb615bcf9872d856eee61cb755b8f9872d5d6eee61cb755bbb9872d5d6e3e61cb6eb38003e25230e000f896b75807cc1d856f3e617300000003201011801f307615b8f9872d
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1605193270732) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4600003820008ee621a6b758000382baebcc4f97490af30ee5d26abcc3b97490af313e5d012189f315404d61dcc55add789f3156b75e1dcc550008ee621040024f9884101218773156ebaf30ee5d
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbaebcc4efcc90af313bf3baebcc3afceeba8003bf326aa000efcc90af30ebf3bace000120eb75e27cae2012189f2b8ab75e1dcae2add601f2b8804d007cae201218772b888c38000483
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872462) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 553225521) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x313e61dc00f93e61dcc0f98e627cc380018000), (unpackWindows 14 3 5 0x4d6ab7856ebadc9aa9215baea024004656eb230f759c0020000), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1605193270732) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872462) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 553225521) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part111
