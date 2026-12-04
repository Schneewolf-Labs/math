import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c5134M : Machine 4 := unpackMachine4 1093547257
noncomputable def c5134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c1c3333cc00043f0cfc00f000c3030c3c300c
noncomputable def c5134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdc3f4cfdf3f7fc100f73c1f3043c13f040fd
noncomputable def c5134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c5134tll c5134tlr
noncomputable def c5134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3b30efcc8c0ef038332cccb032fff403230c8f32
noncomputable def c5134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf33f3bfcefc38ccef338c33
noncomputable def c5134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c5134trl c5134trr
noncomputable def c5134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5134tl c5134tr
noncomputable def c5134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5134t⟩
theorem c5134tll_closed : every (GhostNGram.checkLocal c5134M c5134S 1) c5134tll.values = true := by
  decide +kernel
theorem c5134tlr_closed : every (GhostNGram.checkLocal c5134M c5134S 1) c5134tlr.values = true := by
  decide +kernel
theorem c5134tl_closed : every (GhostNGram.checkLocal c5134M c5134S 1) c5134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c5134tll c5134tlr (by decide +kernel) c5134tll_closed c5134tlr_closed
theorem c5134trl_closed : every (GhostNGram.checkLocal c5134M c5134S 1) c5134trl.values = true := by
  decide +kernel
theorem c5134trr_closed : every (GhostNGram.checkLocal c5134M c5134S 1) c5134trr.values = true := by
  decide +kernel
theorem c5134tr_closed : every (GhostNGram.checkLocal c5134M c5134S 1) c5134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c5134trl c5134trr (by decide +kernel) c5134trl_closed c5134trr_closed
theorem c5134t_closed : every (GhostNGram.checkLocal c5134M c5134S 1) c5134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5134tl c5134tr (by decide +kernel) c5134tl_closed c5134tr_closed
noncomputable def c5134 : VerifiedNonhalting4 := ⟨c5134M,
  GhostNGram.check_neverHalts c5134M c5134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5134t_closed)⟩
noncomputable def c5135M : Machine 4 := unpackMachine4 1093547277
noncomputable def c5135tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333ccc0300ccc3303f0cfc00f000c3030c3c000c
noncomputable def c5135tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff7fc103f70fd0f073c1c304cc1f304fc1
noncomputable def c5135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c5135tll c5135tlr
noncomputable def c5135trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e3c3800e303830eccc8f32fff40320ccbf32
noncomputable def c5135trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffccc3333cfcf30f38fce0338ccef33bfce
noncomputable def c5135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c5135trl c5135trr
noncomputable def c5135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5135tl c5135tr
noncomputable def c5135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5135t⟩
theorem c5135tll_closed : every (GhostNGram.checkLocal c5135M c5135S 1) c5135tll.values = true := by
  decide +kernel
theorem c5135tlr_closed : every (GhostNGram.checkLocal c5135M c5135S 1) c5135tlr.values = true := by
  decide +kernel
theorem c5135tl_closed : every (GhostNGram.checkLocal c5135M c5135S 1) c5135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c5135tll c5135tlr (by decide +kernel) c5135tll_closed c5135tlr_closed
theorem c5135trl_closed : every (GhostNGram.checkLocal c5135M c5135S 1) c5135trl.values = true := by
  decide +kernel
theorem c5135trr_closed : every (GhostNGram.checkLocal c5135M c5135S 1) c5135trr.values = true := by
  decide +kernel
theorem c5135tr_closed : every (GhostNGram.checkLocal c5135M c5135S 1) c5135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c5135trl c5135trr (by decide +kernel) c5135trl_closed c5135trr_closed
theorem c5135t_closed : every (GhostNGram.checkLocal c5135M c5135S 1) c5135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5135tl c5135tr (by decide +kernel) c5135tl_closed c5135tr_closed
noncomputable def c5135 : VerifiedNonhalting4 := ⟨c5135M,
  GhostNGram.check_neverHalts c5135M c5135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5135t_closed)⟩
noncomputable def c5136M : Machine 4 := unpackMachine4 1093547297
noncomputable def c5136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff70c100c300c03043fd
noncomputable def c5136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc03333cccceccc8f32fccbcce
noncomputable def c5136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5136tl c5136tr
noncomputable def c5136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5136t⟩
theorem c5136tl_closed : every (GhostNGram.checkLocal c5136M c5136S 1) c5136tl.values = true := by
  decide +kernel
theorem c5136tr_closed : every (GhostNGram.checkLocal c5136M c5136S 1) c5136tr.values = true := by
  decide +kernel
theorem c5136t_closed : every (GhostNGram.checkLocal c5136M c5136S 1) c5136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5136tl c5136tr (by decide +kernel) c5136tl_closed c5136tr_closed
noncomputable def c5136 : VerifiedNonhalting4 := ⟨c5136M,
  GhostNGram.check_neverHalts c5136M c5136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5136t_closed)⟩
noncomputable def c5137M : Machine 4 := unpackMachine4 1093547457
noncomputable def c5137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40c100c303c30070c1
noncomputable def c5137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3333bcce33cc00eccc8f32fccb00e
noncomputable def c5137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5137tl c5137tr
noncomputable def c5137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5137t⟩
theorem c5137tl_closed : every (GhostNGram.checkLocal c5137M c5137S 1) c5137tl.values = true := by
  decide +kernel
theorem c5137tr_closed : every (GhostNGram.checkLocal c5137M c5137S 1) c5137tr.values = true := by
  decide +kernel
theorem c5137t_closed : every (GhostNGram.checkLocal c5137M c5137S 1) c5137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5137tl c5137tr (by decide +kernel) c5137tl_closed c5137tr_closed
noncomputable def c5137 : VerifiedNonhalting4 := ⟨c5137M,
  GhostNGram.check_neverHalts c5137M c5137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5137t_closed)⟩
noncomputable def c5138M : Machine 4 := unpackMachine4 1093547477
noncomputable def c5138tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30703cc3f33fcc3c03f000c303003c33f0
noncomputable def c5138tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fdcf04fc13307cc10f07fc1
noncomputable def c5138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c5138tll c5138tlr
noncomputable def c5138trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc38c0ef03830eccc8f32fff4c320ccbf32
noncomputable def c5138trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff33f3bfcefc38ccef33bc33
noncomputable def c5138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c5138trl c5138trr
noncomputable def c5138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5138tl c5138tr
noncomputable def c5138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5138t⟩
theorem c5138tll_closed : every (GhostNGram.checkLocal c5138M c5138S 1) c5138tll.values = true := by
  decide +kernel
theorem c5138tlr_closed : every (GhostNGram.checkLocal c5138M c5138S 1) c5138tlr.values = true := by
  decide +kernel
theorem c5138tl_closed : every (GhostNGram.checkLocal c5138M c5138S 1) c5138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c5138tll c5138tlr (by decide +kernel) c5138tll_closed c5138tlr_closed
theorem c5138trl_closed : every (GhostNGram.checkLocal c5138M c5138S 1) c5138trl.values = true := by
  decide +kernel
theorem c5138trr_closed : every (GhostNGram.checkLocal c5138M c5138S 1) c5138trr.values = true := by
  decide +kernel
theorem c5138tr_closed : every (GhostNGram.checkLocal c5138M c5138S 1) c5138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c5138trl c5138trr (by decide +kernel) c5138trl_closed c5138trr_closed
theorem c5138t_closed : every (GhostNGram.checkLocal c5138M c5138S 1) c5138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5138tl c5138tr (by decide +kernel) c5138tl_closed c5138tr_closed
noncomputable def c5138 : VerifiedNonhalting4 := ⟨c5138M,
  GhostNGram.check_neverHalts c5138M c5138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5138t_closed)⟩
noncomputable def c5139M : Machine 4 := unpackMachine4 1096747217
noncomputable def c5139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff7cfd0ff73fdc30703d00c30010304cfd
noncomputable def c5139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccccef33bc333ccbf32f0c8332cccbc0e
noncomputable def c5139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c5139tl c5139tr
noncomputable def c5139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5139t⟩
theorem c5139tl_closed : every (GhostNGram.checkLocal c5139M c5139S 1) c5139tl.values = true := by
  decide +kernel
theorem c5139tr_closed : every (GhostNGram.checkLocal c5139M c5139S 1) c5139tr.values = true := by
  decide +kernel
theorem c5139t_closed : every (GhostNGram.checkLocal c5139M c5139S 1) c5139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c5139tl c5139tr (by decide +kernel) c5139tl_closed c5139tr_closed
noncomputable def c5139 : VerifiedNonhalting4 := ⟨c5139M,
  GhostNGram.check_neverHalts c5139M c5139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5139t_closed)⟩
noncomputable def c5140M : Machine 4 := unpackMachine4 1099947217
noncomputable def c5140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb3fd3ff7ffd03f70fd00c00c1c3043fd
noncomputable def c5140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfcce30cccf3c038c0eccc8f32fcc8cce
noncomputable def c5140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5140tl c5140tr
noncomputable def c5140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5140t⟩
theorem c5140tl_closed : every (GhostNGram.checkLocal c5140M c5140S 1) c5140tl.values = true := by
  decide +kernel
theorem c5140tr_closed : every (GhostNGram.checkLocal c5140M c5140S 1) c5140tr.values = true := by
  decide +kernel
theorem c5140t_closed : every (GhostNGram.checkLocal c5140M c5140S 1) c5140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5140tl c5140tr (by decide +kernel) c5140tl_closed c5140tr_closed
noncomputable def c5140 : VerifiedNonhalting4 := ⟨c5140M,
  GhostNGram.check_neverHalts c5140M c5140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5140t_closed)⟩
noncomputable def c5141M : Machine 4 := unpackMachine4 2383147217
noncomputable def c5141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccf3f3cccce3ccbf32f3383323ff7ffd0ff403003070c1cff7332
noncomputable def c5141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5141t⟩
theorem c5141t_closed : every (GhostNGram.checkLocal c5141M c5141S 1) c5141t.values = true := by
  decide +kernel
noncomputable def c5141 : VerifiedNonhalting4 := ⟨c5141M,
  GhostNGram.check_neverHalts c5141M c5141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5141t_closed)⟩
noncomputable def c5142M : Machine 4 := unpackMachine4 2392747217
noncomputable def c5142tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0f40c3d0f0f4f0c1000c3c03000307f0c1
noncomputable def c5142tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcff433fd3cff7f33d00cf4333d3ccf403fd
noncomputable def c5142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261181) c5142tll c5142tlr
noncomputable def c5142trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc3bf0f20cc3830f20ccc8f332fccc8f0f2
noncomputable def c5142trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03ff0f33c03c30f30c338f0cefc338f0f3
noncomputable def c5142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c5142trl c5142trr
noncomputable def c5142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c5142tl c5142tr
noncomputable def c5142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c5142t⟩
theorem c5142tll_closed : every (GhostNGram.checkLocal c5142M c5142S 2) c5142tll.values = true := by
  decide +kernel
theorem c5142tlr_closed : every (GhostNGram.checkLocal c5142M c5142S 2) c5142tlr.values = true := by
  decide +kernel
theorem c5142tl_closed : every (GhostNGram.checkLocal c5142M c5142S 2) c5142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261181) c5142tll c5142tlr (by decide +kernel) c5142tll_closed c5142tlr_closed
theorem c5142trl_closed : every (GhostNGram.checkLocal c5142M c5142S 2) c5142trl.values = true := by
  decide +kernel
theorem c5142trr_closed : every (GhostNGram.checkLocal c5142M c5142S 2) c5142trr.values = true := by
  decide +kernel
theorem c5142tr_closed : every (GhostNGram.checkLocal c5142M c5142S 2) c5142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c5142trl c5142trr (by decide +kernel) c5142trl_closed c5142trr_closed
theorem c5142t_closed : every (GhostNGram.checkLocal c5142M c5142S 2) c5142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c5142tl c5142tr (by decide +kernel) c5142tl_closed c5142tr_closed
noncomputable def c5142 : VerifiedNonhalting4 := ⟨c5142M,
  GhostNGram.check_neverHalts c5142M c5142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5142t_closed)⟩
noncomputable def c5143M : Machine 4 := unpackMachine4 15192747217
noncomputable def c5143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f433d33f4c3d00c3c300307c3d
noncomputable def c5143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3333cfc0ef0c833233c8cce
noncomputable def c5143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5143tl c5143tr
noncomputable def c5143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5143t⟩
theorem c5143tl_closed : every (GhostNGram.checkLocal c5143M c5143S 1) c5143tl.values = true := by
  decide +kernel
theorem c5143tr_closed : every (GhostNGram.checkLocal c5143M c5143S 1) c5143tr.values = true := by
  decide +kernel
theorem c5143t_closed : every (GhostNGram.checkLocal c5143M c5143S 1) c5143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5143tl c5143tr (by decide +kernel) c5143tl_closed c5143tr_closed
noncomputable def c5143 : VerifiedNonhalting4 := ⟨c5143M,
  GhostNGram.check_neverHalts c5143M c5143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5143t_closed)⟩
noncomputable def c5144M : Machine 4 := unpackMachine4 1125547257
noncomputable def c5144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf333fbc330cc8c32f0cbc3ef3f40c133f7c0c00c3c30c0043fd
noncomputable def c5144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5144t⟩
theorem c5144t_closed : every (GhostNGram.checkLocal c5144M c5144S 1) c5144t.values = true := by
  decide +kernel
noncomputable def c5144 : VerifiedNonhalting4 := ⟨c5144M,
  GhostNGram.check_neverHalts c5144M c5144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5144t_closed)⟩
noncomputable def c5145M : Machine 4 := unpackMachine4 1125547277
noncomputable def c5145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd33f7cfd0ff70c103f7c0c00c3c3003070fd
noncomputable def c5145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf333fbcfe30cff3230fb332c0c83323ccbc3e
noncomputable def c5145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5145tl c5145tr
noncomputable def c5145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5145t⟩
theorem c5145tl_closed : every (GhostNGram.checkLocal c5145M c5145S 1) c5145tl.values = true := by
  decide +kernel
theorem c5145tr_closed : every (GhostNGram.checkLocal c5145M c5145S 1) c5145tr.values = true := by
  decide +kernel
theorem c5145t_closed : every (GhostNGram.checkLocal c5145M c5145S 1) c5145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5145tl c5145tr (by decide +kernel) c5145tl_closed c5145tr_closed
noncomputable def c5145 : VerifiedNonhalting4 := ⟨c5145M,
  GhostNGram.check_neverHalts c5145M c5145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5145t_closed)⟩
noncomputable def c5146M : Machine 4 := unpackMachine4 1125547297
noncomputable def c5146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd3307cc10ff7c0c00c0cf0f3c00c1
noncomputable def c5146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfcfec0cff3e0cc833e3cf8cfe
noncomputable def c5146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5146tl c5146tr
noncomputable def c5146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5146t⟩
theorem c5146tl_closed : every (GhostNGram.checkLocal c5146M c5146S 1) c5146tl.values = true := by
  decide +kernel
theorem c5146tr_closed : every (GhostNGram.checkLocal c5146M c5146S 1) c5146tr.values = true := by
  decide +kernel
theorem c5146t_closed : every (GhostNGram.checkLocal c5146M c5146S 1) c5146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5146tl c5146tr (by decide +kernel) c5146tl_closed c5146tr_closed
noncomputable def c5146 : VerifiedNonhalting4 := ⟨c5146M,
  GhostNGram.check_neverHalts c5146M c5146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5146t_closed)⟩
noncomputable def c5147M : Machine 4 := unpackMachine4 1125547357
noncomputable def c5147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf333fbc330cc83fdf0cbc3e33f4c3df0f7c0c00c3c300307cfd
noncomputable def c5147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5147t⟩
theorem c5147t_closed : every (GhostNGram.checkLocal c5147M c5147S 1) c5147t.values = true := by
  decide +kernel
noncomputable def c5147 : VerifiedNonhalting4 := ⟨c5147M,
  GhostNGram.check_neverHalts c5147M c5147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5147t_closed)⟩
noncomputable def c5148M : Machine 4 := unpackMachine4 1125547457
noncomputable def c5148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe33ccc3e0ff4332f0f80c133f7c3c00c3c30f007cfd
noncomputable def c5148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5148t⟩
theorem c5148t_closed : every (GhostNGram.checkLocal c5148M c5148S 1) c5148t.values = true := by
  decide +kernel
noncomputable def c5148 : VerifiedNonhalting4 := ⟨c5148M,
  GhostNGram.check_neverHalts c5148M c5148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5148t_closed)⟩
noncomputable def c5149M : Machine 4 := unpackMachine4 1125547477
noncomputable def c5149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cfc3ef0c833233f8cfdf3f7c3c00c3c3003043fd
noncomputable def c5149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5149t⟩
theorem c5149t_closed : every (GhostNGram.checkLocal c5149M c5149S 1) c5149t.values = true := by
  decide +kernel
noncomputable def c5149 : VerifiedNonhalting4 := ⟨c5149M,
  GhostNGram.check_neverHalts c5149M c5149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5149t_closed)⟩
noncomputable def c5150M : Machine 4 := unpackMachine4 1125547497
noncomputable def c5150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30ccbc3e33f8cfdf3f7c3c00c3c3003043fd
noncomputable def c5150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5150t⟩
theorem c5150t_closed : every (GhostNGram.checkLocal c5150M c5150S 1) c5150t.values = true := by
  decide +kernel
noncomputable def c5150 : VerifiedNonhalting4 := ⟨c5150M,
  GhostNGram.check_neverHalts c5150M c5150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5150t_closed)⟩
noncomputable def c5151M : Machine 4 := unpackMachine4 1128747217
noncomputable def c5151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3f0f833230f8cfe0ff4cfdf3f40c100c3c01f0f7c32
noncomputable def c5151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5151t⟩
theorem c5151t_closed : every (GhostNGram.checkLocal c5151M c5151S 1) c5151t.values = true := by
  decide +kernel
noncomputable def c5151 : VerifiedNonhalting4 := ⟨c5151M,
  GhostNGram.check_neverHalts c5151M c5151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5151t_closed)⟩
noncomputable def c5152M : Machine 4 := unpackMachine4 1131947217
noncomputable def c5152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cc332f0f8cfef3f43fd00c00c133f7c32
noncomputable def c5152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5152t⟩
theorem c5152t_closed : every (GhostNGram.checkLocal c5152M c5152S 1) c5152t.values = true := by
  decide +kernel
noncomputable def c5152 : VerifiedNonhalting4 := ⟨c5152M,
  GhostNGram.check_neverHalts c5152M c5152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5152t_closed)⟩
noncomputable def c5153M : Machine 4 := unpackMachine4 2415147217
noncomputable def c5153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cc100c30300307cc1
noncomputable def c5153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3cccfe0cf8f3efcfbcfe
noncomputable def c5153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5153tl c5153tr
noncomputable def c5153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5153t⟩
theorem c5153tl_closed : every (GhostNGram.checkLocal c5153M c5153S 1) c5153tl.values = true := by
  decide +kernel
theorem c5153tr_closed : every (GhostNGram.checkLocal c5153M c5153S 1) c5153tr.values = true := by
  decide +kernel
theorem c5153t_closed : every (GhostNGram.checkLocal c5153M c5153S 1) c5153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5153tl c5153tr (by decide +kernel) c5153tl_closed c5153tr_closed
noncomputable def c5153 : VerifiedNonhalting4 := ⟨c5153M,
  GhostNGram.check_neverHalts c5153M c5153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5153t_closed)⟩
noncomputable def c5154M : Machine 4 := unpackMachine4 15215147217
noncomputable def c5154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3ff0f8cfef0cfcfd0ff40c100c3c3033f4332
noncomputable def c5154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5154t⟩
theorem c5154t_closed : every (GhostNGram.checkLocal c5154M c5154S 1) c5154t.values = true := by
  decide +kernel
noncomputable def c5154 : VerifiedNonhalting4 := ⟨c5154M,
  GhostNGram.check_neverHalts c5154M c5154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5154t_closed)⟩
noncomputable def c5155M : Machine 4 := unpackMachine4 1141547257
noncomputable def c5155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdc0f70c100f40fd3f303cccf330cc00c00cc33300c1
noncomputable def c5155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfcfef0f8cfef0cf3323cc8c32cff4ffd0cc8c3e
noncomputable def c5155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5155tl c5155tr
noncomputable def c5155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5155t⟩
theorem c5155tl_closed : every (GhostNGram.checkLocal c5155M c5155S 1) c5155tl.values = true := by
  decide +kernel
theorem c5155tr_closed : every (GhostNGram.checkLocal c5155M c5155S 1) c5155tr.values = true := by
  decide +kernel
theorem c5155t_closed : every (GhostNGram.checkLocal c5155M c5155S 1) c5155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5155tl c5155tr (by decide +kernel) c5155tl_closed c5155tr_closed
noncomputable def c5155 : VerifiedNonhalting4 := ⟨c5155M,
  GhostNGram.check_neverHalts c5155M c5155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5155t_closed)⟩
noncomputable def c5156M : Machine 4 := unpackMachine4 1141547457
noncomputable def c5156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf333fbc330cc83fdf0cbc3e33f40c1f0f7cfc00c0cfc0ff3cfd
noncomputable def c5156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5156t⟩
theorem c5156t_closed : every (GhostNGram.checkLocal c5156M c5156S 1) c5156t.values = true := by
  decide +kernel
noncomputable def c5156 : VerifiedNonhalting4 := ⟨c5156M,
  GhostNGram.check_neverHalts c5156M c5156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5156t_closed)⟩
noncomputable def c5157M : Machine 4 := unpackMachine4 2370355237
noncomputable def c5157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fcf3333ff32ccc8f3233cfffdcff4ffdc304030c0300c10ff4332
noncomputable def c5157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5157t⟩
theorem c5157t_closed : every (GhostNGram.checkLocal c5157M c5157S 1) c5157t.values = true := by
  decide +kernel
noncomputable def c5157 : VerifiedNonhalting4 := ⟨c5157M,
  GhostNGram.check_neverHalts c5157M c5157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5157t_closed)⟩
noncomputable def c5158M : Machine 4 := unpackMachine4 2370355297
noncomputable def c5158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff70c100c300c03043fd
noncomputable def c5158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333c033ccc8f32fcc8cf3
noncomputable def c5158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5158tl c5158tr
noncomputable def c5158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5158t⟩
theorem c5158tl_closed : every (GhostNGram.checkLocal c5158M c5158S 1) c5158tl.values = true := by
  decide +kernel
theorem c5158tr_closed : every (GhostNGram.checkLocal c5158M c5158S 1) c5158tr.values = true := by
  decide +kernel
theorem c5158t_closed : every (GhostNGram.checkLocal c5158M c5158S 1) c5158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5158tl c5158tr (by decide +kernel) c5158tl_closed c5158tr_closed
noncomputable def c5158 : VerifiedNonhalting4 := ⟨c5158M,
  GhostNGram.check_neverHalts c5158M c5158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5158t_closed)⟩
noncomputable def c5159M : Machine 4 := unpackMachine4 2370355537
noncomputable def c5159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c33233cc0c100c0cf0c0f03fd
noncomputable def c5159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5159t⟩
theorem c5159t_closed : every (GhostNGram.checkLocal c5159M c5159S 1) c5159t.values = true := by
  decide +kernel
noncomputable def c5159 : VerifiedNonhalting4 := ⟨c5159M,
  GhostNGram.check_neverHalts c5159M c5159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5159t_closed)⟩
noncomputable def c5160M : Machine 4 := unpackMachine4 2370355597
noncomputable def c5160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0cc8cf30304030c0f03fd
noncomputable def c5160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5160t⟩
theorem c5160t_closed : every (GhostNGram.checkLocal c5160M c5160S 1) c5160t.values = true := by
  decide +kernel
noncomputable def c5160 : VerifiedNonhalting4 := ⟨c5160M,
  GhostNGram.check_neverHalts c5160M c5160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5160t_closed)⟩
noncomputable def c5161M : Machine 4 := unpackMachine4 4933555217
noncomputable def c5161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fcf3333f00e3ccbf3233cc3323ff7ffd0ff403003070c1cff7332
noncomputable def c5161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5161t⟩
theorem c5161t_closed : every (GhostNGram.checkLocal c5161M c5161S 1) c5161t.values = true := by
  decide +kernel
noncomputable def c5161 : VerifiedNonhalting4 := ⟨c5161M,
  GhostNGram.check_neverHalts c5161M c5161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5161t_closed)⟩
noncomputable def c5162M : Machine 4 := unpackMachine4 4949555217
noncomputable def c5162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff43fd33f7cfdcff70c103f7c3000c0c3003070fd
noncomputable def c5162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3ccc0ff03f00e30ccf320ccb332fcc8cf3
noncomputable def c5162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5162tl c5162tr
noncomputable def c5162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5162t⟩
theorem c5162tl_closed : every (GhostNGram.checkLocal c5162M c5162S 1) c5162tl.values = true := by
  decide +kernel
theorem c5162tr_closed : every (GhostNGram.checkLocal c5162M c5162S 1) c5162tr.values = true := by
  decide +kernel
theorem c5162t_closed : every (GhostNGram.checkLocal c5162M c5162S 1) c5162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5162tl c5162tr (by decide +kernel) c5162tl_closed c5162tr_closed
noncomputable def c5162 : VerifiedNonhalting4 := ⟨c5162M,
  GhostNGram.check_neverHalts c5162M c5162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5162t_closed)⟩
noncomputable def c5163M : Machine 4 := unpackMachine4 4965555217
noncomputable def c5163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdc0c83fdcff4ffdc3040fd00c0c3003070fd
noncomputable def c5163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3303cccfc0f8c33ccc8f32fcc8cf3
noncomputable def c5163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5163tl c5163tr
noncomputable def c5163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5163t⟩
theorem c5163tl_closed : every (GhostNGram.checkLocal c5163M c5163S 1) c5163tl.values = true := by
  decide +kernel
theorem c5163tr_closed : every (GhostNGram.checkLocal c5163M c5163S 1) c5163tr.values = true := by
  decide +kernel
theorem c5163t_closed : every (GhostNGram.checkLocal c5163M c5163S 1) c5163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5163tl c5163tr (by decide +kernel) c5163tl_closed c5163tr_closed
noncomputable def c5163 : VerifiedNonhalting4 := ⟨c5163M,
  GhostNGram.check_neverHalts c5163M c5163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5163t_closed)⟩
noncomputable def c5164M : Machine 4 := unpackMachine4 4981555217
noncomputable def c5164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f03e33cc3fd00c0cf00304332
noncomputable def c5164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5164t⟩
theorem c5164t_closed : every (GhostNGram.checkLocal c5164M c5164S 1) c5164t.values = true := by
  decide +kernel
noncomputable def c5164 : VerifiedNonhalting4 := ⟨c5164M,
  GhostNGram.check_neverHalts c5164M c5164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5164t_closed)⟩
noncomputable def c5165M : Machine 4 := unpackMachine4 6210355217
noncomputable def c5165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8ffdfff43fd00c00c1c3073fd
noncomputable def c5165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333ccf33ccbf3200cfcf3
noncomputable def c5165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5165tl c5165tr
noncomputable def c5165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5165t⟩
theorem c5165tl_closed : every (GhostNGram.checkLocal c5165M c5165S 1) c5165tl.values = true := by
  decide +kernel
theorem c5165tr_closed : every (GhostNGram.checkLocal c5165M c5165S 1) c5165tr.values = true := by
  decide +kernel
theorem c5165t_closed : every (GhostNGram.checkLocal c5165M c5165S 1) c5165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5165tl c5165tr (by decide +kernel) c5165tl_closed c5165tr_closed
noncomputable def c5165 : VerifiedNonhalting4 := ⟨c5165M,
  GhostNGram.check_neverHalts c5165M c5165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5165t_closed)⟩
noncomputable def c5166M : Machine 4 := unpackMachine4 15170355277
noncomputable def c5166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd33f7cfd0ff70c103f7c0c00c3c3003070fd
noncomputable def c5166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3ccc3ff0fff3230cf332c0c83323cc8cf3
noncomputable def c5166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5166tl c5166tr
noncomputable def c5166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5166t⟩
theorem c5166tl_closed : every (GhostNGram.checkLocal c5166M c5166S 1) c5166tl.values = true := by
  decide +kernel
theorem c5166tr_closed : every (GhostNGram.checkLocal c5166M c5166S 1) c5166tr.values = true := by
  decide +kernel
theorem c5166t_closed : every (GhostNGram.checkLocal c5166M c5166S 1) c5166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5166tl c5166tr (by decide +kernel) c5166tl_closed c5166tr_closed
noncomputable def c5166 : VerifiedNonhalting4 := ⟨c5166M,
  GhostNGram.check_neverHalts c5166M c5166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5166t_closed)⟩
noncomputable def c5167M : Machine 4 := unpackMachine4 15170355337
noncomputable def c5167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ff433233cfc0c00c000c30300c1
noncomputable def c5167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5167t⟩
theorem c5167t_closed : every (GhostNGram.checkLocal c5167M c5167S 1) c5167t.values = true := by
  decide +kernel
noncomputable def c5167 : VerifiedNonhalting4 := ⟨c5167M,
  GhostNGram.check_neverHalts c5167M c5167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5167t_closed)⟩
noncomputable def c5168M : Machine 4 := unpackMachine4 15170355477
noncomputable def c5168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffc33f0c833233cccfdf3f7c3c00c3c3003043fd
noncomputable def c5168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5168t⟩
theorem c5168t_closed : every (GhostNGram.checkLocal c5168M c5168S 1) c5168t.values = true := by
  decide +kernel
noncomputable def c5168 : VerifiedNonhalting4 := ⟨c5168M,
  GhostNGram.check_neverHalts c5168M c5168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5168t_closed)⟩
noncomputable def c5169M : Machine 4 := unpackMachine4 15170355537
noncomputable def c5169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fc3320f043fd33cfffc0ff0ffc33f00300fc3c3cf3f00c1
noncomputable def c5169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5169t⟩
theorem c5169t_closed : every (GhostNGram.checkLocal c5169M c5169S 1) c5169t.values = true := by
  decide +kernel
noncomputable def c5169 : VerifiedNonhalting4 := ⟨c5169M,
  GhostNGram.check_neverHalts c5169M c5169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5169t_closed)⟩
noncomputable def c5170M : Machine 4 := unpackMachine4 17765555217
noncomputable def c5170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffc330ccbc3e33cfcfd0ff40c100c3c3033f7c32
noncomputable def c5170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5170t⟩
theorem c5170t_closed : every (GhostNGram.checkLocal c5170M c5170S 1) c5170t.values = true := by
  decide +kernel
noncomputable def c5170 : VerifiedNonhalting4 := ⟨c5170M,
  GhostNGram.check_neverHalts c5170M c5170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5170t_closed)⟩
noncomputable def c5171M : Machine 4 := unpackMachine4 2370387237
noncomputable def c5171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccbc33200cc8c3fdf0ff7033200ff400c1c0304c0cc000c3000cf033303fd
noncomputable def c5171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3c33cf0c3cf30f3ccf3f3ff23ffcbcff2c3fc8cff20ffcbfff2
noncomputable def c5171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c5171tl c5171tr
noncomputable def c5171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c5171t⟩
theorem c5171tl_closed : every (GhostNGram.checkLocal c5171M c5171S 2) c5171tl.values = true := by
  decide +kernel
theorem c5171tr_closed : every (GhostNGram.checkLocal c5171M c5171S 2) c5171tr.values = true := by
  decide +kernel
theorem c5171t_closed : every (GhostNGram.checkLocal c5171M c5171S 2) c5171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c5171tl c5171tr (by decide +kernel) c5171tl_closed c5171tr_closed
noncomputable def c5171 : VerifiedNonhalting4 := ⟨c5171M,
  GhostNGram.check_neverHalts c5171M c5171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5171t_closed)⟩
noncomputable def c5172M : Machine 4 := unpackMachine4 2370387297
noncomputable def c5172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cc80ff2c0ccbc3fd00cc8c332c0ff700c100ff7c0cc000c0c0cc00304c3fd
noncomputable def c5172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3c33cfcc3cf000fccf3cfff2fffc83ff233fcbcff2cffc830f3
noncomputable def c5172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c5172tl c5172tr
noncomputable def c5172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c5172t⟩
theorem c5172tl_closed : every (GhostNGram.checkLocal c5172M c5172S 2) c5172tl.values = true := by
  decide +kernel
theorem c5172tr_closed : every (GhostNGram.checkLocal c5172M c5172S 2) c5172tr.values = true := by
  decide +kernel
theorem c5172t_closed : every (GhostNGram.checkLocal c5172M c5172S 2) c5172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c5172tl c5172tr (by decide +kernel) c5172tl_closed c5172tr_closed
noncomputable def c5172 : VerifiedNonhalting4 := ⟨c5172M,
  GhostNGram.check_neverHalts c5172M c5172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5172t_closed)⟩
noncomputable def c5173M : Machine 4 := unpackMachine4 2370387337
noncomputable def c5173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333c3f20ff433233cc0c1c3333ccc03003030c0f30cc300fd
noncomputable def c5173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5173t⟩
theorem c5173t_closed : every (GhostNGram.checkLocal c5173M c5173S 1) c5173t.values = true := by
  decide +kernel
noncomputable def c5173 : VerifiedNonhalting4 := ⟨c5173M,
  GhostNGram.check_neverHalts c5173M c5173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5173t_closed)⟩
noncomputable def c5174M : Machine 4 := unpackMachine4 2370387397
noncomputable def c5174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333cf330fc8c3333cc3fd03040fdc330030c03330ccf30332
noncomputable def c5174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5174t⟩
theorem c5174t_closed : every (GhostNGram.checkLocal c5174M c5174S 1) c5174t.values = true := by
  decide +kernel
noncomputable def c5174 : VerifiedNonhalting4 := ⟨c5174M,
  GhostNGram.check_neverHalts c5174M c5174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5174t_closed)⟩
noncomputable def c5175M : Machine 4 := unpackMachine4 2370387537
noncomputable def c5175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33cc3320fc8ff303070fccff0ff000c0cf0c0f03fd
noncomputable def c5175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5175t⟩
theorem c5175t_closed : every (GhostNGram.checkLocal c5175M c5175S 1) c5175t.values = true := by
  decide +kernel
noncomputable def c5175 : VerifiedNonhalting4 := ⟨c5175M,
  GhostNGram.check_neverHalts c5175M c5175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5175t_closed)⟩
noncomputable def c5176M : Machine 4 := unpackMachine4 2370387597
noncomputable def c5176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0fc8cf33fcc0c10ff70fc00c303ccff0332
noncomputable def c5176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5176t⟩
theorem c5176t_closed : every (GhostNGram.checkLocal c5176M c5176S 1) c5176t.values = true := by
  decide +kernel
noncomputable def c5176 : VerifiedNonhalting4 := ⟨c5176M,
  GhostNGram.check_neverHalts c5176M c5176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5176t_closed)⟩
noncomputable def c5177M : Machine 4 := unpackMachine4 4949587217
noncomputable def c5177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333f3cecc3b0ce33cc3f20ff4332030403030c0f3003f700e
noncomputable def c5177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5177t⟩
theorem c5177t_closed : every (GhostNGram.checkLocal c5177M c5177S 1) c5177t.values = true := by
  decide +kernel
noncomputable def c5177 : VerifiedNonhalting4 := ⟨c5177M,
  GhostNGram.check_neverHalts c5177M c5177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5177t_closed)⟩
noncomputable def c5178M : Machine 4 := unpackMachine4 4981587217
noncomputable def c5178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33cf0fecff8ff30fc83fd0cc8ff000c0cf0030703e
noncomputable def c5178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5178t⟩
theorem c5178t_closed : every (GhostNGram.checkLocal c5178M c5178S 1) c5178t.values = true := by
  decide +kernel
noncomputable def c5178 : VerifiedNonhalting4 := ⟨c5178M,
  GhostNGram.check_neverHalts c5178M c5178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5178t_closed)⟩
noncomputable def c5179M : Machine 4 := unpackMachine4 6210387217
noncomputable def c5179tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fc8cff2f0ccb033230cc80ff2f0ff703fd30ff700c1000c000c100ff40332
noncomputable def c5179tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cf0cf3cc0cff033f33cfcc3cc00330c3ccfff20ffcb3ff2fffcb000f
noncomputable def c5179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c5179tl c5179tr
noncomputable def c5179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c5179t⟩
theorem c5179tl_closed : every (GhostNGram.checkLocal c5179M c5179S 2) c5179tl.values = true := by
  decide +kernel
theorem c5179tr_closed : every (GhostNGram.checkLocal c5179M c5179S 2) c5179tr.values = true := by
  decide +kernel
theorem c5179t_closed : every (GhostNGram.checkLocal c5179M c5179S 2) c5179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c5179tl c5179tr (by decide +kernel) c5179tl_closed c5179tr_closed
noncomputable def c5179 : VerifiedNonhalting4 := ⟨c5179M,
  GhostNGram.check_neverHalts c5179M c5179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5179t_closed)⟩
noncomputable def c5180M : Machine 4 := unpackMachine4 15170387337
noncomputable def c5180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fc3f20ff433233cffccfc33cccf0300300030c0c3c300c1
noncomputable def c5180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5180t⟩
theorem c5180t_closed : every (GhostNGram.checkLocal c5180M c5180S 1) c5180t.values = true := by
  decide +kernel
noncomputable def c5180 : VerifiedNonhalting4 := ⟨c5180M,
  GhostNGram.check_neverHalts c5180M c5180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5180t_closed)⟩
noncomputable def c5181M : Machine 4 := unpackMachine4 15170387537
noncomputable def c5181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c03f0f0f3cfc
noncomputable def c5181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333fc3f20f043fd0cc8cf3
noncomputable def c5181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c5181tl c5181tr
noncomputable def c5181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5181t⟩
theorem c5181tl_closed : every (GhostNGram.checkLocal c5181M c5181S 1) c5181tl.values = true := by
  decide +kernel
theorem c5181tr_closed : every (GhostNGram.checkLocal c5181M c5181S 1) c5181tr.values = true := by
  decide +kernel
theorem c5181t_closed : every (GhostNGram.checkLocal c5181M c5181S 1) c5181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c5181tl c5181tr (by decide +kernel) c5181tl_closed c5181tr_closed
noncomputable def c5181 : VerifiedNonhalting4 := ⟨c5181M,
  GhostNGram.check_neverHalts c5181M c5181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5181t_closed)⟩
noncomputable def c5182M : Machine 4 := unpackMachine4 15170387597
noncomputable def c5182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fc8cf33fcc0c10ff7cfc00c3c3cfff0332
noncomputable def c5182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5182t⟩
theorem c5182t_closed : every (GhostNGram.checkLocal c5182M c5182S 1) c5182t.values = true := by
  decide +kernel
noncomputable def c5182 : VerifiedNonhalting4 := ⟨c5182M,
  GhostNGram.check_neverHalts c5182M c5182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5182t_closed)⟩
noncomputable def c5183M : Machine 4 := unpackMachine4 1157467257
noncomputable def c5183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf30cc80ce0f380c100340cc00c000c0004032
noncomputable def c5183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5183t⟩
theorem c5183t_closed : every (GhostNGram.checkLocal c5183M c5183S 1) c5183t.values = true := by
  decide +kernel
noncomputable def c5183 : VerifiedNonhalting4 := ⟨c5183M,
  GhostNGram.check_neverHalts c5183M c5183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5183t_closed)⟩
noncomputable def c5184M : Machine 4 := unpackMachine4 1157547257
noncomputable def c5184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32c30403d00cb0cc000700c00c000c03300c1
noncomputable def c5184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33f38c33f0cccce0f380ceccc8f32c33b3ce
noncomputable def c5184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5184tl c5184tr
noncomputable def c5184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5184t⟩
theorem c5184tl_closed : every (GhostNGram.checkLocal c5184M c5184S 1) c5184tl.values = true := by
  decide +kernel
theorem c5184tr_closed : every (GhostNGram.checkLocal c5184M c5184S 1) c5184tr.values = true := by
  decide +kernel
theorem c5184t_closed : every (GhostNGram.checkLocal c5184M c5184S 1) c5184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5184tl c5184tr (by decide +kernel) c5184tl_closed c5184tr_closed
noncomputable def c5184 : VerifiedNonhalting4 := ⟨c5184M,
  GhostNGram.check_neverHalts c5184M c5184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5184t_closed)⟩
noncomputable def c5185M : Machine 4 := unpackMachine4 1157555257
noncomputable def c5185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf30cc80ce0f380c100f40cc00c000c0004032
noncomputable def c5185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5185t⟩
theorem c5185t_closed : every (GhostNGram.checkLocal c5185M c5185S 1) c5185t.values = true := by
  decide +kernel
noncomputable def c5185 : VerifiedNonhalting4 := ⟨c5185M,
  GhostNGram.check_neverHalts c5185M c5185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5185t_closed)⟩
noncomputable def c5186M : Machine 4 := unpackMachine4 1157443277
noncomputable def c5186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf300383ce03040300330332
noncomputable def c5186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5186t⟩
theorem c5186t_closed : every (GhostNGram.checkLocal c5186M c5186S 1) c5186t.values = true := by
  decide +kernel
noncomputable def c5186 : VerifiedNonhalting4 := ⟨c5186M,
  GhostNGram.check_neverHalts c5186M c5186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5186t_closed)⟩
noncomputable def c5187M : Machine 4 := unpackMachine4 3717443297
noncomputable def c5187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf320ccb332c0cb0c100c8c32c0070cc000700c00c000c03300c1
noncomputable def c5187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f33ccc33f0cfcf33f383cecf3b0cec3c80ce3338033
noncomputable def c5187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5187tl c5187tr
noncomputable def c5187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5187t⟩
theorem c5187tl_closed : every (GhostNGram.checkLocal c5187M c5187S 1) c5187tl.values = true := by
  decide +kernel
theorem c5187tr_closed : every (GhostNGram.checkLocal c5187M c5187S 1) c5187tr.values = true := by
  decide +kernel
theorem c5187t_closed : every (GhostNGram.checkLocal c5187M c5187S 1) c5187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5187tl c5187tr (by decide +kernel) c5187tl_closed c5187tr_closed
noncomputable def c5187 : VerifiedNonhalting4 := ⟨c5187M,
  GhostNGram.check_neverHalts c5187M c5187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5187t_closed)⟩
noncomputable def c5188M : Machine 4 := unpackMachine4 16517443297
noncomputable def c5188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00383ce33cc0c100c00cc3004332
noncomputable def c5188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5188t⟩
theorem c5188t_closed : every (GhostNGram.checkLocal c5188M c5188S 1) c5188t.values = true := by
  decide +kernel
noncomputable def c5188 : VerifiedNonhalting4 := ⟨c5188M,
  GhostNGram.check_neverHalts c5188M c5188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5188t_closed)⟩
noncomputable def c5189M : Machine 4 := unpackMachine4 22917443297
noncomputable def c5189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0f38cf303040300330332
noncomputable def c5189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5189t⟩
theorem c5189t_closed : every (GhostNGram.checkLocal c5189M c5189S 1) c5189t.values = true := by
  decide +kernel
noncomputable def c5189 : VerifiedNonhalting4 := ⟨c5189M,
  GhostNGram.check_neverHalts c5189M c5189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5189t_closed)⟩
noncomputable def c5190M : Machine 4 := unpackMachine4 3717443397
noncomputable def c5190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc8f32c3073010304c32c33330c033300c00c000c0c33001
noncomputable def c5190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f33ccf33fccfcf3f0cc03330cc3ce0338cce3f38333
noncomputable def c5190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5190tl c5190tr
noncomputable def c5190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5190t⟩
theorem c5190tl_closed : every (GhostNGram.checkLocal c5190M c5190S 1) c5190tl.values = true := by
  decide +kernel
theorem c5190tr_closed : every (GhostNGram.checkLocal c5190M c5190S 1) c5190tr.values = true := by
  decide +kernel
theorem c5190t_closed : every (GhostNGram.checkLocal c5190M c5190S 1) c5190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5190tl c5190tr (by decide +kernel) c5190tl_closed c5190tr_closed
noncomputable def c5190 : VerifiedNonhalting4 := ⟨c5190M,
  GhostNGram.check_neverHalts c5190M c5190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5190t_closed)⟩
noncomputable def c5191M : Machine 4 := unpackMachine4 16517443397
noncomputable def c5191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3307cc1fc043ccf0040c1cfc30f00fc333000c303003c00cc
noncomputable def c5191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfccf30f383333fccc0e0c383323f07fc103c8f0e
noncomputable def c5191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c5191tl c5191tr
noncomputable def c5191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5191t⟩
theorem c5191tl_closed : every (GhostNGram.checkLocal c5191M c5191S 1) c5191tl.values = true := by
  decide +kernel
theorem c5191tr_closed : every (GhostNGram.checkLocal c5191M c5191S 1) c5191tr.values = true := by
  decide +kernel
theorem c5191t_closed : every (GhostNGram.checkLocal c5191M c5191S 1) c5191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c5191tl c5191tr (by decide +kernel) c5191tl_closed c5191tr_closed
noncomputable def c5191 : VerifiedNonhalting4 := ⟨c5191M,
  GhostNGram.check_neverHalts c5191M c5191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5191t_closed)⟩
noncomputable def c5192M : Machine 4 := unpackMachine4 1157587437
noncomputable def c5192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf333f43320f380fc00c3c3030f00c1
noncomputable def c5192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5192t⟩
theorem c5192t_closed : every (GhostNGram.checkLocal c5192M c5192S 1) c5192t.values = true := by
  decide +kernel
noncomputable def c5192 : VerifiedNonhalting4 := ⟨c5192M,
  GhostNGram.check_neverHalts c5192M c5192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5192t_closed)⟩
noncomputable def c5193M : Machine 4 := unpackMachine4 1157467457
noncomputable def c5193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb0c13037032c3f0c0100c003c03f00c1
noncomputable def c5193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccfce30cccf3c3383ce003b00e033b3ce
noncomputable def c5193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5193tl c5193tr
noncomputable def c5193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5193t⟩
theorem c5193tl_closed : every (GhostNGram.checkLocal c5193M c5193S 1) c5193tl.values = true := by
  decide +kernel
theorem c5193tr_closed : every (GhostNGram.checkLocal c5193M c5193S 1) c5193tr.values = true := by
  decide +kernel
theorem c5193t_closed : every (GhostNGram.checkLocal c5193M c5193S 1) c5193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5193tl c5193tr (by decide +kernel) c5193tl_closed c5193tr_closed
noncomputable def c5193 : VerifiedNonhalting4 := ⟨c5193M,
  GhostNGram.check_neverHalts c5193M c5193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5193t_closed)⟩
noncomputable def c5194M : Machine 4 := unpackMachine4 1157547457
noncomputable def c5194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3230f7c320cc8c0103040fc00c303cc3f30c1
noncomputable def c5194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccfceff3bc33f3383ce003b00e333b3ce
noncomputable def c5194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c5194tl c5194tr
noncomputable def c5194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5194t⟩
theorem c5194tl_closed : every (GhostNGram.checkLocal c5194M c5194S 1) c5194tl.values = true := by
  decide +kernel
theorem c5194tr_closed : every (GhostNGram.checkLocal c5194M c5194S 1) c5194tr.values = true := by
  decide +kernel
theorem c5194t_closed : every (GhostNGram.checkLocal c5194M c5194S 1) c5194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c5194tl c5194tr (by decide +kernel) c5194tl_closed c5194tr_closed
noncomputable def c5194 : VerifiedNonhalting4 := ⟨c5194M,
  GhostNGram.check_neverHalts c5194M c5194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5194t_closed)⟩
noncomputable def c5195M : Machine 4 := unpackMachine4 1157555457
noncomputable def c5195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccb0c130f4332c3f0c0100c303c03f00c1
noncomputable def c5195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f3bc3333cc3ce003b00e333b3ce
noncomputable def c5195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5195tl c5195tr
noncomputable def c5195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5195t⟩
theorem c5195tl_closed : every (GhostNGram.checkLocal c5195M c5195S 1) c5195tl.values = true := by
  decide +kernel
theorem c5195tr_closed : every (GhostNGram.checkLocal c5195M c5195S 1) c5195tr.values = true := by
  decide +kernel
theorem c5195t_closed : every (GhostNGram.checkLocal c5195M c5195S 1) c5195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5195tl c5195tr (by decide +kernel) c5195tl_closed c5195tr_closed
noncomputable def c5195 : VerifiedNonhalting4 := ⟨c5195M,
  GhostNGram.check_neverHalts c5195M c5195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5195t_closed)⟩
noncomputable def c5196M : Machine 4 := unpackMachine4 1157443477
noncomputable def c5196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc320f073c1c3073fc0304cc1c3f303c03f00f000c30300fc03fc
noncomputable def c5196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333ccfcef0cfcf30f3b30e3338c0eccc8f320c3b3ce
noncomputable def c5196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5196tl c5196tr
noncomputable def c5196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c5196t⟩
theorem c5196tl_closed : every (GhostNGram.checkLocal c5196M c5196S 1) c5196tl.values = true := by
  decide +kernel
theorem c5196tr_closed : every (GhostNGram.checkLocal c5196M c5196S 1) c5196tr.values = true := by
  decide +kernel
theorem c5196t_closed : every (GhostNGram.checkLocal c5196M c5196S 1) c5196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5196tl c5196tr (by decide +kernel) c5196tl_closed c5196tr_closed
noncomputable def c5196 : VerifiedNonhalting4 := ⟨c5196M,
  GhostNGram.check_neverHalts c5196M c5196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5196t_closed)⟩
noncomputable def c5197M : Machine 4 := unpackMachine4 3717443497
noncomputable def c5197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc80c1c304c3203f30fc00c003cc0f3001
noncomputable def c5197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3303cc33f0cccf30f3b3ce033b0ce3338fce
noncomputable def c5197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5197tl c5197tr
noncomputable def c5197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5197t⟩
theorem c5197tl_closed : every (GhostNGram.checkLocal c5197M c5197S 1) c5197tl.values = true := by
  decide +kernel
theorem c5197tr_closed : every (GhostNGram.checkLocal c5197M c5197S 1) c5197tr.values = true := by
  decide +kernel
theorem c5197t_closed : every (GhostNGram.checkLocal c5197M c5197S 1) c5197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5197tl c5197tr (by decide +kernel) c5197tl_closed c5197tr_closed
noncomputable def c5197 : VerifiedNonhalting4 := ⟨c5197M,
  GhostNGram.check_neverHalts c5197M c5197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5197t_closed)⟩
noncomputable def c5198M : Machine 4 := unpackMachine4 15237443597
noncomputable def c5198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff3fcccff33cc3f20f383f303043fcfff00fc00c3c3cf3f0332
noncomputable def c5198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5198t⟩
theorem c5198t_closed : every (GhostNGram.checkLocal c5198M c5198S 1) c5198t.values = true := by
  decide +kernel
noncomputable def c5198 : VerifiedNonhalting4 := ⟨c5198M,
  GhostNGram.check_neverHalts c5198M c5198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5198t_closed)⟩
noncomputable def c5199M : Machine 4 := unpackMachine4 1160651277
noncomputable def c5199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333cc33203383ce00340cd00c000c0304032
noncomputable def c5199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5199t⟩
theorem c5199t_closed : every (GhostNGram.checkLocal c5199M c5199S 1) c5199t.values = true := by
  decide +kernel
noncomputable def c5199 : VerifiedNonhalting4 := ⟨c5199M,
  GhostNGram.check_neverHalts c5199M c5199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5199t_closed)⟩
noncomputable def c5200M : Machine 4 := unpackMachine4 1160651477
noncomputable def c5200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203370cd30cb0c100c003c030700d
noncomputable def c5200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cf3ce3cc8cce0f38fce
noncomputable def c5200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5200tl c5200tr
noncomputable def c5200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5200t⟩
theorem c5200tl_closed : every (GhostNGram.checkLocal c5200M c5200S 1) c5200tl.values = true := by
  decide +kernel
theorem c5200tr_closed : every (GhostNGram.checkLocal c5200M c5200S 1) c5200tr.values = true := by
  decide +kernel
theorem c5200t_closed : every (GhostNGram.checkLocal c5200M c5200S 1) c5200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5200tl c5200tr (by decide +kernel) c5200tl_closed c5200tr_closed
noncomputable def c5200 : VerifiedNonhalting4 := ⟨c5200M,
  GhostNGram.check_neverHalts c5200M c5200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5200t_closed)⟩
noncomputable def c5201M : Machine 4 := unpackMachine4 1160651497
noncomputable def c5201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0ce0f38c3300340cd00c003c0304332
noncomputable def c5201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5201t⟩
theorem c5201t_closed : every (GhostNGram.checkLocal c5201M c5201S 1) c5201t.values = true := by
  decide +kernel
noncomputable def c5201 : VerifiedNonhalting4 := ⟨c5201M,
  GhostNGram.check_neverHalts c5201M c5201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5201t_closed)⟩
noncomputable def c5202M : Machine 4 := unpackMachine4 1160667217
noncomputable def c5202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf300380ce0f380cd00c80c100c00010034332
noncomputable def c5202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5202t⟩
theorem c5202t_closed : every (GhostNGram.checkLocal c5202M c5202S 1) c5202t.values = true := by
  decide +kernel
noncomputable def c5202 : VerifiedNonhalting4 := ⟨c5202M,
  GhostNGram.check_neverHalts c5202M c5202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5202t_closed)⟩
noncomputable def c5203M : Machine 4 := unpackMachine4 2440675217
noncomputable def c5203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0f38cf303340300304332
noncomputable def c5203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5203t⟩
theorem c5203t_closed : every (GhostNGram.checkLocal c5203M c5203S 1) c5203t.values = true := by
  decide +kernel
noncomputable def c5203 : VerifiedNonhalting4 := ⟨c5203M,
  GhostNGram.check_neverHalts c5203M c5203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5203t_closed)⟩
noncomputable def c5204M : Machine 4 := unpackMachine4 8840675217
noncomputable def c5204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0f38cf303340300304332
noncomputable def c5204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5204t⟩
theorem c5204t_closed : every (GhostNGram.checkLocal c5204M c5204S 1) c5204t.values = true := by
  decide +kernel
noncomputable def c5204 : VerifiedNonhalting4 := ⟨c5204M,
  GhostNGram.check_neverHalts c5204M c5204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5204t_closed)⟩
noncomputable def c5205M : Machine 4 := unpackMachine4 15240675217
noncomputable def c5205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3ce33cc0cd00c0c300304332
noncomputable def c5205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5205t⟩
theorem c5205t_closed : every (GhostNGram.checkLocal c5205M c5205S 1) c5205t.values = true := by
  decide +kernel
noncomputable def c5205 : VerifiedNonhalting4 := ⟨c5205M,
  GhostNGram.check_neverHalts c5205M c5205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5205t_closed)⟩
noncomputable def c5206M : Machine 4 := unpackMachine4 21640675217
noncomputable def c5206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3fcc3ce33cc03f0f343c103343f000c00f00304332
noncomputable def c5206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5206t⟩
theorem c5206t_closed : every (GhostNGram.checkLocal c5206M c5206S 1) c5206t.values = true := by
  decide +kernel
noncomputable def c5206 : VerifiedNonhalting4 := ⟨c5206M,
  GhostNGram.check_neverHalts c5206M c5206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5206t_closed)⟩
noncomputable def c5207M : Machine 4 := unpackMachine4 2440715217
noncomputable def c5207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334cc10f04fc1c3c33f000c3030ccc00c1
noncomputable def c5207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f33ccff3303c3ce0cc80f20c38333
noncomputable def c5207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5207tl c5207tr
noncomputable def c5207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5207t⟩
theorem c5207tl_closed : every (GhostNGram.checkLocal c5207M c5207S 1) c5207tl.values = true := by
  decide +kernel
theorem c5207tr_closed : every (GhostNGram.checkLocal c5207M c5207S 1) c5207tr.values = true := by
  decide +kernel
theorem c5207t_closed : every (GhostNGram.checkLocal c5207M c5207S 1) c5207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5207tl c5207tr (by decide +kernel) c5207tl_closed c5207tr_closed
noncomputable def c5207 : VerifiedNonhalting4 := ⟨c5207M,
  GhostNGram.check_neverHalts c5207M c5207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5207t_closed)⟩
noncomputable def c5208M : Machine 4 := unpackMachine4 15240715217
noncomputable def c5208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff003040cd33c3cf000c3c30fcc0ff0
noncomputable def c5208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcff330fc33f0f383333f3433203c8cf3
noncomputable def c5208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5208tl c5208tr
noncomputable def c5208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5208t⟩
theorem c5208tl_closed : every (GhostNGram.checkLocal c5208M c5208S 1) c5208tl.values = true := by
  decide +kernel
theorem c5208tr_closed : every (GhostNGram.checkLocal c5208M c5208S 1) c5208tr.values = true := by
  decide +kernel
theorem c5208t_closed : every (GhostNGram.checkLocal c5208M c5208S 1) c5208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5208tl c5208tr (by decide +kernel) c5208tl_closed c5208tr_closed
noncomputable def c5208 : VerifiedNonhalting4 := ⟨c5208M,
  GhostNGram.check_neverHalts c5208M c5208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5208t_closed)⟩
noncomputable def c5209M : Machine 4 := unpackMachine4 1160731277
noncomputable def c5209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80fdc3f703203070c100c0c30303003d
noncomputable def c5209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f38c3333cc3ce3cc80cec33b3ce
noncomputable def c5209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5209tl c5209tr
noncomputable def c5209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5209t⟩
theorem c5209tl_closed : every (GhostNGram.checkLocal c5209M c5209S 1) c5209tl.values = true := by
  decide +kernel
theorem c5209tr_closed : every (GhostNGram.checkLocal c5209M c5209S 1) c5209tr.values = true := by
  decide +kernel
theorem c5209t_closed : every (GhostNGram.checkLocal c5209M c5209S 1) c5209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5209tl c5209tr (by decide +kernel) c5209tl_closed c5209tr_closed
noncomputable def c5209 : VerifiedNonhalting4 := ⟨c5209M,
  GhostNGram.check_neverHalts c5209M c5209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5209t_closed)⟩
noncomputable def c5210M : Machine 4 := unpackMachine4 1160731477
noncomputable def c5210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc80fdc3f7c3203070c100c0c3030f303d
noncomputable def c5210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cffcef0cccf30f3b3cefcc8ccef338fce
noncomputable def c5210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5210tl c5210tr
noncomputable def c5210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5210t⟩
theorem c5210tl_closed : every (GhostNGram.checkLocal c5210M c5210S 1) c5210tl.values = true := by
  decide +kernel
theorem c5210tr_closed : every (GhostNGram.checkLocal c5210M c5210S 1) c5210tr.values = true := by
  decide +kernel
theorem c5210t_closed : every (GhostNGram.checkLocal c5210M c5210S 1) c5210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5210tl c5210tr (by decide +kernel) c5210tl_closed c5210tr_closed
noncomputable def c5210 : VerifiedNonhalting4 := ⟨c5210M,
  GhostNGram.check_neverHalts c5210M c5210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5210t_closed)⟩
noncomputable def c5211M : Machine 4 := unpackMachine4 1160731497
noncomputable def c5211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c0f40fdc3f40c100c0c3030f30c1
noncomputable def c5211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cf3ce3cc8cce0f38fce
noncomputable def c5211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5211tl c5211tr
noncomputable def c5211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5211t⟩
theorem c5211tl_closed : every (GhostNGram.checkLocal c5211M c5211S 1) c5211tl.values = true := by
  decide +kernel
theorem c5211tr_closed : every (GhostNGram.checkLocal c5211M c5211S 1) c5211tr.values = true := by
  decide +kernel
theorem c5211t_closed : every (GhostNGram.checkLocal c5211M c5211S 1) c5211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5211tl c5211tr (by decide +kernel) c5211tl_closed c5211tr_closed
noncomputable def c5211 : VerifiedNonhalting4 := ⟨c5211M,
  GhostNGram.check_neverHalts c5211M c5211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5211t_closed)⟩
noncomputable def c5212M : Machine 4 := unpackMachine4 1160747217
noncomputable def c5212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203f70fd30cb0c100c3001030703d
noncomputable def c5212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f3bc3333cc3ce3cc8c0e333b3ce
noncomputable def c5212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5212tl c5212tr
noncomputable def c5212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5212t⟩
theorem c5212tl_closed : every (GhostNGram.checkLocal c5212M c5212S 1) c5212tl.values = true := by
  decide +kernel
theorem c5212tr_closed : every (GhostNGram.checkLocal c5212M c5212S 1) c5212tr.values = true := by
  decide +kernel
theorem c5212t_closed : every (GhostNGram.checkLocal c5212M c5212S 1) c5212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5212tl c5212tr (by decide +kernel) c5212tl_closed c5212tr_closed
noncomputable def c5212 : VerifiedNonhalting4 := ⟨c5212M,
  GhostNGram.check_neverHalts c5212M c5212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5212t_closed)⟩
noncomputable def c5213M : Machine 4 := unpackMachine4 2440755217
noncomputable def c5213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c30e0f38cf333040fd00c30300304332
noncomputable def c5213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5213t⟩
theorem c5213t_closed : every (GhostNGram.checkLocal c5213M c5213S 1) c5213t.values = true := by
  decide +kernel
noncomputable def c5213 : VerifiedNonhalting4 := ⟨c5213M,
  GhostNGram.check_neverHalts c5213M c5213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5213t_closed)⟩
noncomputable def c5214M : Machine 4 := unpackMachine4 15240755217
noncomputable def c5214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc3320f38cf303f4cfd00c3c300307cfd
noncomputable def c5214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5214t⟩
theorem c5214t_closed : every (GhostNGram.checkLocal c5214M c5214S 1) c5214t.values = true := by
  decide +kernel
noncomputable def c5214 : VerifiedNonhalting4 := ⟨c5214M,
  GhostNGram.check_neverHalts c5214M c5214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5214t_closed)⟩
noncomputable def c5215M : Machine 4 := unpackMachine4 1163843217
noncomputable def c5215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf303383ce30cc33200c00c100c800e
noncomputable def c5215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5215t⟩
theorem c5215t_closed : every (GhostNGram.checkLocal c5215M c5215S 1) c5215t.values = true := by
  decide +kernel
noncomputable def c5215 : VerifiedNonhalting4 := ⟨c5215M,
  GhostNGram.check_neverHalts c5215M c5215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5215t_closed)⟩
noncomputable def c5216M : Machine 4 := unpackMachine4 2447043257
noncomputable def c5216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f38c3333cc0320cc800100c000c03040ce
noncomputable def c5216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5216t⟩
theorem c5216t_closed : every (GhostNGram.checkLocal c5216M c5216S 1) c5216t.values = true := by
  decide +kernel
noncomputable def c5216 : VerifiedNonhalting4 := ⟨c5216M,
  GhostNGram.check_neverHalts c5216M c5216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5216t_closed)⟩
noncomputable def c5217M : Machine 4 := unpackMachine4 2447043457
noncomputable def c5217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2c3c83f23cc8332ccc80f2c304c01030403c00c3030c0f0cc1
noncomputable def c5217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33cccf303ccf3f3cc0cf00cf3ce3f3b30ec03830e0f380f3
noncomputable def c5217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c5217tl c5217tr
noncomputable def c5217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5217t⟩
theorem c5217tl_closed : every (GhostNGram.checkLocal c5217M c5217S 1) c5217tl.values = true := by
  decide +kernel
theorem c5217tr_closed : every (GhostNGram.checkLocal c5217M c5217S 1) c5217tr.values = true := by
  decide +kernel
theorem c5217t_closed : every (GhostNGram.checkLocal c5217M c5217S 1) c5217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c5217tl c5217tr (by decide +kernel) c5217tl_closed c5217tr_closed
noncomputable def c5217 : VerifiedNonhalting4 := ⟨c5217M,
  GhostNGram.check_neverHalts c5217M c5217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5217t_closed)⟩
noncomputable def c5218M : Machine 4 := unpackMachine4 3727051217
noncomputable def c5218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f38cf300340300304332
noncomputable def c5218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5218t⟩
theorem c5218t_closed : every (GhostNGram.checkLocal c5218M c5218S 1) c5218t.values = true := by
  decide +kernel
noncomputable def c5218 : VerifiedNonhalting4 := ⟨c5218M,
  GhostNGram.check_neverHalts c5218M c5218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5218t_closed)⟩
noncomputable def c5219M : Machine 4 := unpackMachine4 15247043237
noncomputable def c5219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbcc10cc83f2f0300c100c30303030cc1
noncomputable def c5219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fccf303fccff0f380f30c38f0efc3b0f3
noncomputable def c5219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5219tl c5219tr
noncomputable def c5219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5219t⟩
theorem c5219tl_closed : every (GhostNGram.checkLocal c5219M c5219S 1) c5219tl.values = true := by
  decide +kernel
theorem c5219tr_closed : every (GhostNGram.checkLocal c5219M c5219S 1) c5219tr.values = true := by
  decide +kernel
theorem c5219t_closed : every (GhostNGram.checkLocal c5219M c5219S 1) c5219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5219tl c5219tr (by decide +kernel) c5219tl_closed c5219tr_closed
noncomputable def c5219 : VerifiedNonhalting4 := ⟨c5219M,
  GhostNGram.check_neverHalts c5219M c5219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5219t_closed)⟩
noncomputable def c5220M : Machine 4 := unpackMachine4 15247043337
noncomputable def c5220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3ce33cc0c100c000c3030332
noncomputable def c5220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5220t⟩
theorem c5220t_closed : every (GhostNGram.checkLocal c5220M c5220S 1) c5220t.values = true := by
  decide +kernel
noncomputable def c5220 : VerifiedNonhalting4 := ⟨c5220M,
  GhostNGram.check_neverHalts c5220M c5220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5220t_closed)⟩
noncomputable def c5221M : Machine 4 := unpackMachine4 15247043537
noncomputable def c5221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fcc0ff0f383c10cc8cf33ff0cfc0ff0c3c00c03f003f00c1
noncomputable def c5221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5221t⟩
theorem c5221t_closed : every (GhostNGram.checkLocal c5221M c5221S 1) c5221t.values = true := by
  decide +kernel
noncomputable def c5221 : VerifiedNonhalting4 := ⟨c5221M,
  GhostNGram.check_neverHalts c5221M c5221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5221t_closed)⟩
noncomputable def c5222M : Machine 4 := unpackMachine4 15247043597
noncomputable def c5222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f38cf3030403030f0332
noncomputable def c5222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5222t⟩
theorem c5222t_closed : every (GhostNGram.checkLocal c5222M c5222S 1) c5222t.values = true := by
  decide +kernel
noncomputable def c5222 : VerifiedNonhalting4 := ⟨c5222M,
  GhostNGram.check_neverHalts c5222M c5222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5222t_closed)⟩
noncomputable def c5223M : Machine 4 := unpackMachine4 16527051217
noncomputable def c5223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbc0d0cc83f23307cc100c30300304c0d
noncomputable def c5223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fccf303fccff0f380f30c38f0efc3b0f3
noncomputable def c5223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5223tl c5223tr
noncomputable def c5223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5223t⟩
theorem c5223tl_closed : every (GhostNGram.checkLocal c5223M c5223S 1) c5223tl.values = true := by
  decide +kernel
theorem c5223tr_closed : every (GhostNGram.checkLocal c5223M c5223S 1) c5223tr.values = true := by
  decide +kernel
theorem c5223t_closed : every (GhostNGram.checkLocal c5223M c5223S 1) c5223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5223tl c5223tr (by decide +kernel) c5223tl_closed c5223tr_closed
noncomputable def c5223 : VerifiedNonhalting4 := ⟨c5223M,
  GhostNGram.check_neverHalts c5223M c5223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5223t_closed)⟩
noncomputable def c5224M : Machine 4 := unpackMachine4 2463043217
noncomputable def c5224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320304cc13f070f000c3030ccc33f0
noncomputable def c5224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cff3303c3330c383ce00cccf3
noncomputable def c5224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5224tl c5224tr
noncomputable def c5224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5224t⟩
theorem c5224tl_closed : every (GhostNGram.checkLocal c5224M c5224S 1) c5224tl.values = true := by
  decide +kernel
theorem c5224tr_closed : every (GhostNGram.checkLocal c5224M c5224S 1) c5224tr.values = true := by
  decide +kernel
theorem c5224t_closed : every (GhostNGram.checkLocal c5224M c5224S 1) c5224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5224tl c5224tr (by decide +kernel) c5224tl_closed c5224tr_closed
noncomputable def c5224 : VerifiedNonhalting4 := ⟨c5224M,
  GhostNGram.check_neverHalts c5224M c5224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5224t_closed)⟩
noncomputable def c5225M : Machine 4 := unpackMachine4 3743043217
noncomputable def c5225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c8cce30c83323ccb0c10f0730100c300103073c1
noncomputable def c5225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3c3cff3ffccc0ffccccf33f3bc330ccfcf3
noncomputable def c5225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c5225tl c5225tr
noncomputable def c5225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5225t⟩
theorem c5225tl_closed : every (GhostNGram.checkLocal c5225M c5225S 1) c5225tl.values = true := by
  decide +kernel
theorem c5225tr_closed : every (GhostNGram.checkLocal c5225M c5225S 1) c5225tr.values = true := by
  decide +kernel
theorem c5225t_closed : every (GhostNGram.checkLocal c5225M c5225S 1) c5225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c5225tl c5225tr (by decide +kernel) c5225tl_closed c5225tr_closed
noncomputable def c5225 : VerifiedNonhalting4 := ⟨c5225M,
  GhostNGram.check_neverHalts c5225M c5225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5225t_closed)⟩
noncomputable def c5226M : Machine 4 := unpackMachine4 8863043477
noncomputable def c5226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f380f233383ce30c833200c003c0304f32
noncomputable def c5226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fffccc0f0c3fcf30ccff3333ccff3
noncomputable def c5226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c5226tl c5226tr
noncomputable def c5226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5226t⟩
theorem c5226tl_closed : every (GhostNGram.checkLocal c5226M c5226S 1) c5226tl.values = true := by
  decide +kernel
theorem c5226tr_closed : every (GhostNGram.checkLocal c5226M c5226S 1) c5226tr.values = true := by
  decide +kernel
theorem c5226t_closed : every (GhostNGram.checkLocal c5226M c5226S 1) c5226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c5226tl c5226tr (by decide +kernel) c5226tl_closed c5226tr_closed
noncomputable def c5226 : VerifiedNonhalting4 := ⟨c5226M,
  GhostNGram.check_neverHalts c5226M c5226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5226t_closed)⟩
noncomputable def c5227M : Machine 4 := unpackMachine4 15263059217
noncomputable def c5227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3700dc30430103043c1ffc3cf03fc3f3000c3c3033c0001
noncomputable def c5227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc80323f37fcdc0cbccd0f370cdcc340cd33373cd
noncomputable def c5227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c5227tll c5227tlr
noncomputable def c5227trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff38c33cf3bcce0f38fcec33bcf2033b0f2fcc80f233c8cce
noncomputable def c5227trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f30ffc3fccffcf33fcff33ccccf3333cfff3
noncomputable def c5227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c5227trl c5227trr
noncomputable def c5227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5227tl c5227tr
noncomputable def c5227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c5227t⟩
theorem c5227tll_closed : every (GhostNGram.checkLocal c5227M c5227S 1) c5227tll.values = true := by
  decide +kernel
theorem c5227tlr_closed : every (GhostNGram.checkLocal c5227M c5227S 1) c5227tlr.values = true := by
  decide +kernel
theorem c5227tl_closed : every (GhostNGram.checkLocal c5227M c5227S 1) c5227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c5227tll c5227tlr (by decide +kernel) c5227tll_closed c5227tlr_closed
theorem c5227trl_closed : every (GhostNGram.checkLocal c5227M c5227S 1) c5227trl.values = true := by
  decide +kernel
theorem c5227trr_closed : every (GhostNGram.checkLocal c5227M c5227S 1) c5227trr.values = true := by
  decide +kernel
theorem c5227tr_closed : every (GhostNGram.checkLocal c5227M c5227S 1) c5227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c5227trl c5227trr (by decide +kernel) c5227trl_closed c5227trr_closed
theorem c5227t_closed : every (GhostNGram.checkLocal c5227M c5227S 1) c5227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5227tl c5227tr (by decide +kernel) c5227tl_closed c5227tr_closed
noncomputable def c5227 : VerifiedNonhalting4 := ⟨c5227M,
  GhostNGram.check_neverHalts c5227M c5227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5227t_closed)⟩
noncomputable def c5228M : Machine 4 := unpackMachine4 15263067217
noncomputable def c5228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c038ccd3f34332f3c3ff000c3c30fcc00c1
noncomputable def c5228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcf3333ccff3cf38c33033b0ce0f38333
noncomputable def c5228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c5228tl c5228tr
noncomputable def c5228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5228t⟩
theorem c5228tl_closed : every (GhostNGram.checkLocal c5228M c5228S 1) c5228tl.values = true := by
  decide +kernel
theorem c5228tr_closed : every (GhostNGram.checkLocal c5228M c5228S 1) c5228tr.values = true := by
  decide +kernel
theorem c5228t_closed : every (GhostNGram.checkLocal c5228M c5228S 1) c5228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c5228tl c5228tr (by decide +kernel) c5228tl_closed c5228tr_closed
noncomputable def c5228 : VerifiedNonhalting4 := ⟨c5228M,
  GhostNGram.check_neverHalts c5228M c5228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5228t_closed)⟩
noncomputable def c5229M : Machine 4 := unpackMachine4 15263099217
noncomputable def c5229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd00c80c10c34ccdf3c3ff000c3c30fcc0001
noncomputable def c5229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccf33fccc3f30cc33303c80ce0f38f33
noncomputable def c5229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5229tl c5229tr
noncomputable def c5229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5229t⟩
theorem c5229tl_closed : every (GhostNGram.checkLocal c5229M c5229S 1) c5229tl.values = true := by
  decide +kernel
theorem c5229tr_closed : every (GhostNGram.checkLocal c5229M c5229S 1) c5229tr.values = true := by
  decide +kernel
theorem c5229t_closed : every (GhostNGram.checkLocal c5229M c5229S 1) c5229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5229tl c5229tr (by decide +kernel) c5229tl_closed c5229tr_closed
noncomputable def c5229 : VerifiedNonhalting4 := ⟨c5229M,
  GhostNGram.check_neverHalts c5229M c5229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5229t_closed)⟩
noncomputable def c5230M : Machine 4 := unpackMachine4 15263107217
noncomputable def c5230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320304ccd3f37cf000c3c30fcc3ff0
noncomputable def c5230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcff330fc3330c383ce00cccf3
noncomputable def c5230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5230tl c5230tr
noncomputable def c5230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5230t⟩
theorem c5230tl_closed : every (GhostNGram.checkLocal c5230M c5230S 1) c5230tl.values = true := by
  decide +kernel
theorem c5230tr_closed : every (GhostNGram.checkLocal c5230M c5230S 1) c5230tr.values = true := by
  decide +kernel
theorem c5230t_closed : every (GhostNGram.checkLocal c5230M c5230S 1) c5230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5230tl c5230tr (by decide +kernel) c5230tl_closed c5230tr_closed
noncomputable def c5230 : VerifiedNonhalting4 := ⟨c5230M,
  GhostNGram.check_neverHalts c5230M c5230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5230t_closed)⟩
noncomputable def c5231M : Machine 4 := unpackMachine4 15263115217
noncomputable def c5231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf37ff00304ccd33c3cf000c3c30fcc0ff0
noncomputable def c5231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3fccc3f0cfc3330cc80f20f38cf3
noncomputable def c5231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5231tl c5231tr
noncomputable def c5231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5231t⟩
theorem c5231tl_closed : every (GhostNGram.checkLocal c5231M c5231S 1) c5231tl.values = true := by
  decide +kernel
theorem c5231tr_closed : every (GhostNGram.checkLocal c5231M c5231S 1) c5231tr.values = true := by
  decide +kernel
theorem c5231t_closed : every (GhostNGram.checkLocal c5231M c5231S 1) c5231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5231tl c5231tr (by decide +kernel) c5231tl_closed c5231tr_closed
noncomputable def c5231 : VerifiedNonhalting4 := ⟨c5231M,
  GhostNGram.check_neverHalts c5231M c5231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5231t_closed)⟩
noncomputable def c5232M : Machine 4 := unpackMachine4 15263139217
noncomputable def c5232tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf007cf0ffc0f3000c0c30f0c3f30
noncomputable def c5232tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4f3dfcf4c3d0307cc1ff07c3d
noncomputable def c5232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c5232tll c5232tlr
noncomputable def c5232trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c38c0ef038332f3f4ffdfff40f2
noncomputable def c5232trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3ff0fcff30f3833333cc03f
noncomputable def c5232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c5232trl c5232trr
noncomputable def c5232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5232tl c5232tr
noncomputable def c5232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5232t⟩
theorem c5232tll_closed : every (GhostNGram.checkLocal c5232M c5232S 1) c5232tll.values = true := by
  decide +kernel
theorem c5232tlr_closed : every (GhostNGram.checkLocal c5232M c5232S 1) c5232tlr.values = true := by
  decide +kernel
theorem c5232tl_closed : every (GhostNGram.checkLocal c5232M c5232S 1) c5232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c5232tll c5232tlr (by decide +kernel) c5232tll_closed c5232tlr_closed
theorem c5232trl_closed : every (GhostNGram.checkLocal c5232M c5232S 1) c5232trl.values = true := by
  decide +kernel
theorem c5232trr_closed : every (GhostNGram.checkLocal c5232M c5232S 1) c5232trr.values = true := by
  decide +kernel
theorem c5232tr_closed : every (GhostNGram.checkLocal c5232M c5232S 1) c5232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c5232trl c5232trr (by decide +kernel) c5232trl_closed c5232trr_closed
theorem c5232t_closed : every (GhostNGram.checkLocal c5232M c5232S 1) c5232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5232tl c5232tr (by decide +kernel) c5232tl_closed c5232tr_closed
noncomputable def c5232 : VerifiedNonhalting4 := ⟨c5232M,
  GhostNGram.check_neverHalts c5232M c5232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5232t_closed)⟩
noncomputable def c5233M : Machine 4 := unpackMachine4 15263147217
noncomputable def c5233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8cfd3ff4332f3c3ff000c3c30fcc00c1
noncomputable def c5233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f33ccff330fffcefc3bcce0f38333
noncomputable def c5233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c5233tl c5233tr
noncomputable def c5233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5233t⟩
theorem c5233tl_closed : every (GhostNGram.checkLocal c5233M c5233S 1) c5233tl.values = true := by
  decide +kernel
theorem c5233tr_closed : every (GhostNGram.checkLocal c5233M c5233S 1) c5233tr.values = true := by
  decide +kernel
theorem c5233t_closed : every (GhostNGram.checkLocal c5233M c5233S 1) c5233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c5233tl c5233tr (by decide +kernel) c5233tl_closed c5233tr_closed
noncomputable def c5233 : VerifiedNonhalting4 := ⟨c5233M,
  GhostNGram.check_neverHalts c5233M c5233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5233t_closed)⟩
noncomputable def c5234M : Machine 4 := unpackMachine4 15263179217
noncomputable def c5234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03043c133f7cf000c3c30fcc3ff0
noncomputable def c5234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcff330fc3330cc80f20f38cf3
noncomputable def c5234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5234tl c5234tr
noncomputable def c5234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5234t⟩
theorem c5234tl_closed : every (GhostNGram.checkLocal c5234M c5234S 1) c5234tl.values = true := by
  decide +kernel
theorem c5234tr_closed : every (GhostNGram.checkLocal c5234M c5234S 1) c5234tr.values = true := by
  decide +kernel
theorem c5234t_closed : every (GhostNGram.checkLocal c5234M c5234S 1) c5234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5234tl c5234tr (by decide +kernel) c5234tl_closed c5234tr_closed
noncomputable def c5234 : VerifiedNonhalting4 := ⟨c5234M,
  GhostNGram.check_neverHalts c5234M c5234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5234t_closed)⟩
noncomputable def c5235M : Machine 4 := unpackMachine4 15263187217
noncomputable def c5235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcff330fc33303c83ce33ccffd0304cfdf3c0030f0c3f30ffc0332
noncomputable def c5235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5235t⟩
theorem c5235t_closed : every (GhostNGram.checkLocal c5235M c5235S 1) c5235t.values = true := by
  decide +kernel
noncomputable def c5235 : VerifiedNonhalting4 := ⟨c5235M,
  GhostNGram.check_neverHalts c5235M c5235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5235t_closed)⟩
noncomputable def c5236M : Machine 4 := unpackMachine4 16543043217
noncomputable def c5236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbcc1ff043323c07f0100c0c01f0040c1
noncomputable def c5236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcff300fcc3f00cc3333038f0e0f38cf3
noncomputable def c5236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c5236tl c5236tr
noncomputable def c5236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5236t⟩
theorem c5236tl_closed : every (GhostNGram.checkLocal c5236M c5236S 1) c5236tl.values = true := by
  decide +kernel
theorem c5236tr_closed : every (GhostNGram.checkLocal c5236M c5236S 1) c5236tr.values = true := by
  decide +kernel
theorem c5236t_closed : every (GhostNGram.checkLocal c5236M c5236S 1) c5236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c5236tl c5236tr (by decide +kernel) c5236tl_closed c5236tr_closed
noncomputable def c5236 : VerifiedNonhalting4 := ⟨c5236M,
  GhostNGram.check_neverHalts c5236M c5236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5236t_closed)⟩
noncomputable def c5237M : Machine 4 := unpackMachine4 1189443237
noncomputable def c5237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfffe33cf3fefcc83fe3ffb332c304332f330030c030ccc0304f32
noncomputable def c5237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5237t⟩
theorem c5237t_closed : every (GhostNGram.checkLocal c5237M c5237S 1) c5237t.values = true := by
  decide +kernel
noncomputable def c5237 : VerifiedNonhalting4 := ⟨c5237M,
  GhostNGram.check_neverHalts c5237M c5237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5237t_closed)⟩
noncomputable def c5238M : Machine 4 := unpackMachine4 1189467257
noncomputable def c5238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33230cb00d00cbc320307cccc007c0c00c0c0c33330c1
noncomputable def c5238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc333ffbffef0cfcfe0ffb0fefcc80fe33fb3fe
noncomputable def c5238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5238tl c5238tr
noncomputable def c5238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5238t⟩
theorem c5238tl_closed : every (GhostNGram.checkLocal c5238M c5238S 1) c5238tl.values = true := by
  decide +kernel
theorem c5238tr_closed : every (GhostNGram.checkLocal c5238M c5238S 1) c5238tr.values = true := by
  decide +kernel
theorem c5238t_closed : every (GhostNGram.checkLocal c5238M c5238S 1) c5238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5238tl c5238tr (by decide +kernel) c5238tl_closed c5238tr_closed
noncomputable def c5238 : VerifiedNonhalting4 := ⟨c5238M,
  GhostNGram.check_neverHalts c5238M c5238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5238t_closed)⟩
noncomputable def c5239M : Machine 4 := unpackMachine4 1189515257
noncomputable def c5239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80c1c034ccc00c0c0cf033001
noncomputable def c5239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0cfcfe0cc80fe33f83fe
noncomputable def c5239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5239tl c5239tr
noncomputable def c5239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5239t⟩
theorem c5239tl_closed : every (GhostNGram.checkLocal c5239M c5239S 1) c5239tl.values = true := by
  decide +kernel
theorem c5239tr_closed : every (GhostNGram.checkLocal c5239M c5239S 1) c5239tr.values = true := by
  decide +kernel
theorem c5239t_closed : every (GhostNGram.checkLocal c5239M c5239S 1) c5239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5239tl c5239tr (by decide +kernel) c5239tl_closed c5239tr_closed
noncomputable def c5239 : VerifiedNonhalting4 := ⟨c5239M,
  GhostNGram.check_neverHalts c5239M c5239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5239t_closed)⟩
noncomputable def c5240M : Machine 4 := unpackMachine4 1189547257
noncomputable def c5240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320ccb0c1c0f4c32f33300100c3c0c33300c1
noncomputable def c5240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccffefffbc33f3f83fe3ccbf3233fb3fe
noncomputable def c5240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5240tl c5240tr
noncomputable def c5240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5240t⟩
theorem c5240tl_closed : every (GhostNGram.checkLocal c5240M c5240S 1) c5240tl.values = true := by
  decide +kernel
theorem c5240tr_closed : every (GhostNGram.checkLocal c5240M c5240S 1) c5240tr.values = true := by
  decide +kernel
theorem c5240t_closed : every (GhostNGram.checkLocal c5240M c5240S 1) c5240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5240tl c5240tr (by decide +kernel) c5240tl_closed c5240tr_closed
noncomputable def c5240 : VerifiedNonhalting4 := ⟨c5240M,
  GhostNGram.check_neverHalts c5240M c5240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5240t_closed)⟩
noncomputable def c5241M : Machine 4 := unpackMachine4 1189555257
noncomputable def c5241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8c32c30703df0cbcccc007c0c00c0c0c33300c1
noncomputable def c5241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc333ffbffef0cfcfe0ffb0fefcc80fe33fb3fe
noncomputable def c5241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5241tl c5241tr
noncomputable def c5241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5241t⟩
theorem c5241tl_closed : every (GhostNGram.checkLocal c5241M c5241S 1) c5241tl.values = true := by
  decide +kernel
theorem c5241tr_closed : every (GhostNGram.checkLocal c5241M c5241S 1) c5241tr.values = true := by
  decide +kernel
theorem c5241t_closed : every (GhostNGram.checkLocal c5241M c5241S 1) c5241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5241tl c5241tr (by decide +kernel) c5241tl_closed c5241tr_closed
noncomputable def c5241 : VerifiedNonhalting4 := ⟨c5241M,
  GhostNGram.check_neverHalts c5241M c5241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5241t_closed)⟩
noncomputable def c5242M : Machine 4 := unpackMachine4 1189595257
noncomputable def c5242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc83fe0304030333303d
noncomputable def c5242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5242t⟩
theorem c5242t_closed : every (GhostNGram.checkLocal c5242M c5242S 1) c5242t.values = true := by
  decide +kernel
noncomputable def c5242 : VerifiedNonhalting4 := ⟨c5242M,
  GhostNGram.check_neverHalts c5242M c5242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5242t_closed)⟩
noncomputable def c5243M : Machine 4 := unpackMachine4 1189451277
noncomputable def c5243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320ccb0cdc3040cd00c8cccf33000c00c0c3030300c1
noncomputable def c5243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33ffbffe30cf0fe0ffb03e3ccbf3203fb3fe
noncomputable def c5243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5243tl c5243tr
noncomputable def c5243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5243t⟩
theorem c5243tl_closed : every (GhostNGram.checkLocal c5243M c5243S 1) c5243tl.values = true := by
  decide +kernel
theorem c5243tr_closed : every (GhostNGram.checkLocal c5243M c5243S 1) c5243tr.values = true := by
  decide +kernel
theorem c5243t_closed : every (GhostNGram.checkLocal c5243M c5243S 1) c5243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5243tl c5243tr (by decide +kernel) c5243tl_closed c5243tr_closed
noncomputable def c5243 : VerifiedNonhalting4 := ⟨c5243M,
  GhostNGram.check_neverHalts c5243M c5243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5243t_closed)⟩
noncomputable def c5244M : Machine 4 := unpackMachine4 1189459277
noncomputable def c5244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c80cdc30400dc337ccc0004c0c00c0c3033300c1
noncomputable def c5244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfffecff8ffe30cc0fec3fbf32ccc8f32c0f83fe
noncomputable def c5244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5244tl c5244tr
noncomputable def c5244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5244t⟩
theorem c5244tl_closed : every (GhostNGram.checkLocal c5244M c5244S 1) c5244tl.values = true := by
  decide +kernel
theorem c5244tr_closed : every (GhostNGram.checkLocal c5244M c5244S 1) c5244tr.values = true := by
  decide +kernel
theorem c5244t_closed : every (GhostNGram.checkLocal c5244M c5244S 1) c5244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5244tl c5244tr (by decide +kernel) c5244tl_closed c5244tr_closed
noncomputable def c5244 : VerifiedNonhalting4 := ⟨c5244M,
  GhostNGram.check_neverHalts c5244M c5244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5244t_closed)⟩
noncomputable def c5245M : Machine 4 := unpackMachine4 1189467277
noncomputable def c5245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc80cdc334332f3300c100c0c3033330c1
noncomputable def c5245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbffe33cc3fefcc803ec0fb3fe
noncomputable def c5245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5245tl c5245tr
noncomputable def c5245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5245t⟩
theorem c5245tl_closed : every (GhostNGram.checkLocal c5245M c5245S 1) c5245tl.values = true := by
  decide +kernel
theorem c5245tr_closed : every (GhostNGram.checkLocal c5245M c5245S 1) c5245tr.values = true := by
  decide +kernel
theorem c5245t_closed : every (GhostNGram.checkLocal c5245M c5245S 1) c5245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5245tl c5245tr (by decide +kernel) c5245tl_closed c5245tr_closed
noncomputable def c5245 : VerifiedNonhalting4 := ⟨c5245M,
  GhostNGram.check_neverHalts c5245M c5245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5245t_closed)⟩
noncomputable def c5246M : Machine 4 := unpackMachine4 1189491277
noncomputable def c5246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33000c1ccfc33ff00c3303f30cc3c00330000c330300ccc33cf0
noncomputable def c5246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f30f3ccc33e33cf803fe33f340332303340ccd30f34c03e
noncomputable def c5246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c5246tl c5246tr
noncomputable def c5246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c5246t⟩
theorem c5246tl_closed : every (GhostNGram.checkLocal c5246M c5246S 2) c5246tl.values = true := by
  decide +kernel
theorem c5246tr_closed : every (GhostNGram.checkLocal c5246M c5246S 2) c5246tr.values = true := by
  decide +kernel
theorem c5246t_closed : every (GhostNGram.checkLocal c5246M c5246S 2) c5246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c5246tl c5246tr (by decide +kernel) c5246tl_closed c5246tr_closed
noncomputable def c5246 : VerifiedNonhalting4 := ⟨c5246M,
  GhostNGram.check_neverHalts c5246M c5246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5246t_closed)⟩
noncomputable def c5247M : Machine 4 := unpackMachine4 1189507277
noncomputable def c5247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c3040cdc337ccc00c0c3033300c1
noncomputable def c5247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbffe33cc3fe3ccbf32c0fb3fe
noncomputable def c5247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5247tl c5247tr
noncomputable def c5247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5247t⟩
theorem c5247tl_closed : every (GhostNGram.checkLocal c5247M c5247S 1) c5247tl.values = true := by
  decide +kernel
theorem c5247tr_closed : every (GhostNGram.checkLocal c5247M c5247S 1) c5247tr.values = true := by
  decide +kernel
theorem c5247t_closed : every (GhostNGram.checkLocal c5247M c5247S 1) c5247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5247tl c5247tr (by decide +kernel) c5247tl_closed c5247tr_closed
noncomputable def c5247 : VerifiedNonhalting4 := ⟨c5247M,
  GhostNGram.check_neverHalts c5247M c5247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5247t_closed)⟩
noncomputable def c5248M : Machine 4 := unpackMachine4 1189531277
noncomputable def c5248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb33203f70fdc0cbccc0304c0c00c0c3033330c1
noncomputable def c5248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccffefff8c33c3f83fefccb03e03fb3fe
noncomputable def c5248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5248tl c5248tr
noncomputable def c5248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5248t⟩
theorem c5248tl_closed : every (GhostNGram.checkLocal c5248M c5248S 1) c5248tl.values = true := by
  decide +kernel
theorem c5248tr_closed : every (GhostNGram.checkLocal c5248M c5248S 1) c5248tr.values = true := by
  decide +kernel
theorem c5248t_closed : every (GhostNGram.checkLocal c5248M c5248S 1) c5248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5248tl c5248tr (by decide +kernel) c5248tl_closed c5248tr_closed
noncomputable def c5248 : VerifiedNonhalting4 := ⟨c5248M,
  GhostNGram.check_neverHalts c5248M c5248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5248t_closed)⟩
noncomputable def c5249M : Machine 4 := unpackMachine4 1189539277
noncomputable def c5249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f7c3dc304c3d03f7cccf007c3000c0c3033300c1
noncomputable def c5249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccffe0ffb3fefffb03e30f8f320ccb332fccbc3e
noncomputable def c5249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5249tl c5249tr
noncomputable def c5249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5249t⟩
theorem c5249tl_closed : every (GhostNGram.checkLocal c5249M c5249S 1) c5249tl.values = true := by
  decide +kernel
theorem c5249tr_closed : every (GhostNGram.checkLocal c5249M c5249S 1) c5249tr.values = true := by
  decide +kernel
theorem c5249t_closed : every (GhostNGram.checkLocal c5249M c5249S 1) c5249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5249tl c5249tr (by decide +kernel) c5249tl_closed c5249tr_closed
noncomputable def c5249 : VerifiedNonhalting4 := ⟨c5249M,
  GhostNGram.check_neverHalts c5249M c5249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5249t_closed)⟩
noncomputable def c5250M : Machine 4 := unpackMachine4 1189547277
noncomputable def c5250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f433203f70fd33f7ccc0307c3000c0c3033330c1
noncomputable def c5250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf3fe3ffbffe30fbc3e3ccbf32c0f83fe
noncomputable def c5250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5250tl c5250tr
noncomputable def c5250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5250t⟩
theorem c5250tl_closed : every (GhostNGram.checkLocal c5250M c5250S 1) c5250tl.values = true := by
  decide +kernel
theorem c5250tr_closed : every (GhostNGram.checkLocal c5250M c5250S 1) c5250tr.values = true := by
  decide +kernel
theorem c5250t_closed : every (GhostNGram.checkLocal c5250M c5250S 1) c5250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5250tl c5250tr (by decide +kernel) c5250tl_closed c5250tr_closed
noncomputable def c5250 : VerifiedNonhalting4 := ⟨c5250M,
  GhostNGram.check_neverHalts c5250M c5250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5250t_closed)⟩
noncomputable def c5251M : Machine 4 := unpackMachine4 1189571277
noncomputable def c5251tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3303ccffc0c0c33303f0cfc0cf000c0c30f3c0ff0
noncomputable def c5251tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0ff4fc1ff040fdc3043c13f33fcc03073c1
noncomputable def c5251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c5251tll c5251tlr
noncomputable def c5251trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e3cfbf32c0f833e0ccb3323ff7ffdc0c8f32
noncomputable def c5251trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffccc3333cfcf3cff8ffe03fb0fe0ffbffe
noncomputable def c5251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c5251trl c5251trr
noncomputable def c5251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c5251tl c5251tr
noncomputable def c5251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5251t⟩
theorem c5251tll_closed : every (GhostNGram.checkLocal c5251M c5251S 1) c5251tll.values = true := by
  decide +kernel
theorem c5251tlr_closed : every (GhostNGram.checkLocal c5251M c5251S 1) c5251tlr.values = true := by
  decide +kernel
theorem c5251tl_closed : every (GhostNGram.checkLocal c5251M c5251S 1) c5251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c5251tll c5251tlr (by decide +kernel) c5251tll_closed c5251tlr_closed
theorem c5251trl_closed : every (GhostNGram.checkLocal c5251M c5251S 1) c5251trl.values = true := by
  decide +kernel
theorem c5251trr_closed : every (GhostNGram.checkLocal c5251M c5251S 1) c5251trr.values = true := by
  decide +kernel
theorem c5251tr_closed : every (GhostNGram.checkLocal c5251M c5251S 1) c5251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c5251trl c5251trr (by decide +kernel) c5251trl_closed c5251trr_closed
theorem c5251t_closed : every (GhostNGram.checkLocal c5251M c5251S 1) c5251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c5251tl c5251tr (by decide +kernel) c5251tl_closed c5251tr_closed
noncomputable def c5251 : VerifiedNonhalting4 := ⟨c5251M,
  GhostNGram.check_neverHalts c5251M c5251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5251t_closed)⟩
noncomputable def c5252M : Machine 4 := unpackMachine4 1189579277
noncomputable def c5252tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff30c0c3333cccf3c0ff000c0c3033c3ff0
noncomputable def c5252tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff70fd0ff73fd3f07fc1c3043c1cf040fd
noncomputable def c5252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c5252tll c5252tlr
noncomputable def c5252trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf833eccf8f3e3ccbf32c0c8332cccb03e
noncomputable def c5252trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff33ffbffec3f83fecff8c33
noncomputable def c5252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c5252trl c5252trr
noncomputable def c5252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5252tl c5252tr
noncomputable def c5252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5252t⟩
theorem c5252tll_closed : every (GhostNGram.checkLocal c5252M c5252S 1) c5252tll.values = true := by
  decide +kernel
theorem c5252tlr_closed : every (GhostNGram.checkLocal c5252M c5252S 1) c5252tlr.values = true := by
  decide +kernel
theorem c5252tl_closed : every (GhostNGram.checkLocal c5252M c5252S 1) c5252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c5252tll c5252tlr (by decide +kernel) c5252tll_closed c5252tlr_closed
theorem c5252trl_closed : every (GhostNGram.checkLocal c5252M c5252S 1) c5252trl.values = true := by
  decide +kernel
theorem c5252trr_closed : every (GhostNGram.checkLocal c5252M c5252S 1) c5252trr.values = true := by
  decide +kernel
theorem c5252tr_closed : every (GhostNGram.checkLocal c5252M c5252S 1) c5252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c5252trl c5252trr (by decide +kernel) c5252trl_closed c5252trr_closed
theorem c5252t_closed : every (GhostNGram.checkLocal c5252M c5252S 1) c5252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5252tl c5252tr (by decide +kernel) c5252tl_closed c5252tr_closed
noncomputable def c5252 : VerifiedNonhalting4 := ⟨c5252M,
  GhostNGram.check_neverHalts c5252M c5252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5252t_closed)⟩
noncomputable def c5253M : Machine 4 := unpackMachine4 1189595277
noncomputable def c5253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032ccf3000c1303f430cc000c33030cc03033cc
noncomputable def c5253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f3cc0cc30f30cfcc0ffe300f8c0fe00ff8cffe
noncomputable def c5253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c5253tl c5253tr
noncomputable def c5253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c5253t⟩
theorem c5253tl_closed : every (GhostNGram.checkLocal c5253M c5253S 2) c5253tl.values = true := by
  decide +kernel
theorem c5253tr_closed : every (GhostNGram.checkLocal c5253M c5253S 2) c5253tr.values = true := by
  decide +kernel
theorem c5253t_closed : every (GhostNGram.checkLocal c5253M c5253S 2) c5253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c5253tl c5253tr (by decide +kernel) c5253tl_closed c5253tr_closed
noncomputable def c5253 : VerifiedNonhalting4 := ⟨c5253M,
  GhostNGram.check_neverHalts c5253M c5253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5253t_closed)⟩
noncomputable def c5254M : Machine 4 := unpackMachine4 2469443297
noncomputable def c5254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccf3f3ccffe0ffb3fefff8f320ccb33203040303333cccc307f32
noncomputable def c5254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5254t⟩
theorem c5254t_closed : every (GhostNGram.checkLocal c5254M c5254S 1) c5254t.values = true := by
  decide +kernel
noncomputable def c5254 : VerifiedNonhalting4 := ⟨c5254M,
  GhostNGram.check_neverHalts c5254M c5254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5254t_closed)⟩
noncomputable def c5255M : Machine 4 := unpackMachine4 3749443297
noncomputable def c5255tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304001c004ccc00c0c0cf033ccc
noncomputable def c5255tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccbc3200cb03230c8332
noncomputable def c5255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c5255tll c5255tlr
noncomputable def c5255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcf3c03fc33c0ccc3333ccffe0ffb3fe33fbcf203fb0fef3fbffe
noncomputable def c5255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c5255tl c5255tr
noncomputable def c5255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5255t⟩
theorem c5255tll_closed : every (GhostNGram.checkLocal c5255M c5255S 1) c5255tll.values = true := by
  decide +kernel
theorem c5255tlr_closed : every (GhostNGram.checkLocal c5255M c5255S 1) c5255tlr.values = true := by
  decide +kernel
theorem c5255tl_closed : every (GhostNGram.checkLocal c5255M c5255S 1) c5255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c5255tll c5255tlr (by decide +kernel) c5255tll_closed c5255tlr_closed
theorem c5255tr_closed : every (GhostNGram.checkLocal c5255M c5255S 1) c5255tr.values = true := by
  decide +kernel
theorem c5255t_closed : every (GhostNGram.checkLocal c5255M c5255S 1) c5255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c5255tl c5255tr (by decide +kernel) c5255tl_closed c5255tr_closed
noncomputable def c5255 : VerifiedNonhalting4 := ⟨c5255M,
  GhostNGram.check_neverHalts c5255M c5255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5255t_closed)⟩
noncomputable def c5256M : Machine 4 := unpackMachine4 5029443297
noncomputable def c5256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3233cb332c0c83323cc80c1c304ccc00c0c0cf330032
noncomputable def c5256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03fc0f30cccf3f3ccffefff83fe03fb0fecffb033
noncomputable def c5256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c5256tl c5256tr
noncomputable def c5256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5256t⟩
theorem c5256tl_closed : every (GhostNGram.checkLocal c5256M c5256S 1) c5256tl.values = true := by
  decide +kernel
theorem c5256tr_closed : every (GhostNGram.checkLocal c5256M c5256S 1) c5256tr.values = true := by
  decide +kernel
theorem c5256t_closed : every (GhostNGram.checkLocal c5256M c5256S 1) c5256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c5256tl c5256tr (by decide +kernel) c5256tl_closed c5256tr_closed
noncomputable def c5256 : VerifiedNonhalting4 := ⟨c5256M,
  GhostNGram.check_neverHalts c5256M c5256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5256t_closed)⟩
noncomputable def c5257M : Machine 4 := unpackMachine4 17829443297
noncomputable def c5257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3233cb332f0c83323cc80c1c304ccc00c3c0cf330c32
noncomputable def c5257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ffc3ff0cccf3f3ccffefff83fe33fbcfecffb033
noncomputable def c5257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c5257tl c5257tr
noncomputable def c5257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5257t⟩
theorem c5257tl_closed : every (GhostNGram.checkLocal c5257M c5257S 1) c5257tl.values = true := by
  decide +kernel
theorem c5257tr_closed : every (GhostNGram.checkLocal c5257M c5257S 1) c5257tr.values = true := by
  decide +kernel
theorem c5257t_closed : every (GhostNGram.checkLocal c5257M c5257S 1) c5257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c5257tl c5257tr (by decide +kernel) c5257tl_closed c5257tr_closed
noncomputable def c5257 : VerifiedNonhalting4 := ⟨c5257M,
  GhostNGram.check_neverHalts c5257M c5257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5257t_closed)⟩
noncomputable def c5258M : Machine 4 := unpackMachine4 5029443397
noncomputable def c5258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cb332c0c83323cc80c1c304ccc00c0c0cf330032
noncomputable def c5258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330f3c3cc0f003f00f0c3cc3333cf3fec3f83fe3ffbcf3
noncomputable def c5258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c5258tl c5258tr
noncomputable def c5258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5258t⟩
theorem c5258tl_closed : every (GhostNGram.checkLocal c5258M c5258S 1) c5258tl.values = true := by
  decide +kernel
theorem c5258tr_closed : every (GhostNGram.checkLocal c5258M c5258S 1) c5258tr.values = true := by
  decide +kernel
theorem c5258t_closed : every (GhostNGram.checkLocal c5258M c5258S 1) c5258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c5258tl c5258tr (by decide +kernel) c5258tl_closed c5258tr_closed
noncomputable def c5258 : VerifiedNonhalting4 := ⟨c5258M,
  GhostNGram.check_neverHalts c5258M c5258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5258t_closed)⟩
noncomputable def c5259M : Machine 4 := unpackMachine4 17829443397
noncomputable def c5259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f30ffc3ff0cfcfe0ff8cf333cbc320cc8ccc00c3c0c0304cfe
noncomputable def c5259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5259t⟩
theorem c5259t_closed : every (GhostNGram.checkLocal c5259M c5259S 1) c5259t.values = true := by
  decide +kernel
noncomputable def c5259 : VerifiedNonhalting4 := ⟨c5259M,
  GhostNGram.check_neverHalts c5259M c5259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5259t_closed)⟩
noncomputable def c5260M : Machine 4 := unpackMachine4 1189587437
noncomputable def c5260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe33cc3fef3f43323ffbcfc0307c3c00c3c3033f0cfd
noncomputable def c5260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5260t⟩
theorem c5260t_closed : every (GhostNGram.checkLocal c5260M c5260S 1) c5260t.values = true := by
  decide +kernel
noncomputable def c5260 : VerifiedNonhalting4 := ⟨c5260M,
  GhostNGram.check_neverHalts c5260M c5260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5260t_closed)⟩
noncomputable def c5261M : Machine 4 := unpackMachine4 1189467457
noncomputable def c5261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccbccdc0cb0cdf0340cd33340c1f3f3c0130f003030c3c3033f30c1
noncomputable def c5261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf33ff83fecffbffe03f8c3ef0f803e3ccbf32c0fb0fe
noncomputable def c5261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5261tl c5261tr
noncomputable def c5261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5261t⟩
theorem c5261tl_closed : every (GhostNGram.checkLocal c5261M c5261S 1) c5261tl.values = true := by
  decide +kernel
theorem c5261tr_closed : every (GhostNGram.checkLocal c5261M c5261S 1) c5261tr.values = true := by
  decide +kernel
theorem c5261t_closed : every (GhostNGram.checkLocal c5261M c5261S 1) c5261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5261tl c5261tr (by decide +kernel) c5261tl_closed c5261tr_closed
noncomputable def c5261 : VerifiedNonhalting4 := ⟨c5261M,
  GhostNGram.check_neverHalts c5261M c5261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5261t_closed)⟩
noncomputable def c5262M : Machine 4 := unpackMachine4 1189547457
noncomputable def c5262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0307c3d33f4cfc00c3c30f0f3c01
noncomputable def c5262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3fef0cccfe0cc8c3ef0fbcfe
noncomputable def c5262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5262tl c5262tr
noncomputable def c5262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5262t⟩
theorem c5262tl_closed : every (GhostNGram.checkLocal c5262M c5262S 1) c5262tl.values = true := by
  decide +kernel
theorem c5262tr_closed : every (GhostNGram.checkLocal c5262M c5262S 1) c5262tr.values = true := by
  decide +kernel
theorem c5262t_closed : every (GhostNGram.checkLocal c5262M c5262S 1) c5262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5262tl c5262tr (by decide +kernel) c5262tl_closed c5262tr_closed
noncomputable def c5262 : VerifiedNonhalting4 := ⟨c5262M,
  GhostNGram.check_neverHalts c5262M c5262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5262t_closed)⟩
noncomputable def c5263M : Machine 4 := unpackMachine4 1189587457
noncomputable def c5263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0040c1f0f4cfc00c3c30f0f3cfc
noncomputable def c5263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ff8ffefff8cfe0cc8c3ef0fbcfe
noncomputable def c5263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5263tl c5263tr
noncomputable def c5263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5263t⟩
theorem c5263tl_closed : every (GhostNGram.checkLocal c5263M c5263S 1) c5263tl.values = true := by
  decide +kernel
theorem c5263tr_closed : every (GhostNGram.checkLocal c5263M c5263S 1) c5263tr.values = true := by
  decide +kernel
theorem c5263t_closed : every (GhostNGram.checkLocal c5263M c5263S 1) c5263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5263tl c5263tr (by decide +kernel) c5263tl_closed c5263tr_closed
noncomputable def c5263 : VerifiedNonhalting4 := ⟨c5263M,
  GhostNGram.check_neverHalts c5263M c5263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5263t_closed)⟩
noncomputable def c5264M : Machine 4 := unpackMachine4 1189451477
noncomputable def c5264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320ccbccdc304ccd30c8cfcf3f303c00c3c30f0f00c1
noncomputable def c5264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33ffbffef0cfcfe0ffbc3e3ccbf3233fb3fe
noncomputable def c5264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5264tl c5264tr
noncomputable def c5264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5264t⟩
theorem c5264tl_closed : every (GhostNGram.checkLocal c5264M c5264S 1) c5264tl.values = true := by
  decide +kernel
theorem c5264tr_closed : every (GhostNGram.checkLocal c5264M c5264S 1) c5264tr.values = true := by
  decide +kernel
theorem c5264t_closed : every (GhostNGram.checkLocal c5264M c5264S 1) c5264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5264tl c5264tr (by decide +kernel) c5264tl_closed c5264tr_closed
noncomputable def c5264 : VerifiedNonhalting4 := ⟨c5264M,
  GhostNGram.check_neverHalts c5264M c5264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5264t_closed)⟩
noncomputable def c5265M : Machine 4 := unpackMachine4 1189459477
noncomputable def c5265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccb032f0cbccdc034ccd00c80c1f3f0001f0f0030f0c0c3c33f30c1
noncomputable def c5265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3fffb3fe3ff8c33f3fb0fe33fbc3e3ccbf3203f83fe
noncomputable def c5265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5265tl c5265tr
noncomputable def c5265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5265t⟩
theorem c5265tl_closed : every (GhostNGram.checkLocal c5265M c5265S 1) c5265tl.values = true := by
  decide +kernel
theorem c5265tr_closed : every (GhostNGram.checkLocal c5265M c5265S 1) c5265tr.values = true := by
  decide +kernel
theorem c5265t_closed : every (GhostNGram.checkLocal c5265M c5265S 1) c5265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5265tl c5265tr (by decide +kernel) c5265tl_closed c5265tr_closed
noncomputable def c5265 : VerifiedNonhalting4 := ⟨c5265M,
  GhostNGram.check_neverHalts c5265M c5265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5265t_closed)⟩
noncomputable def c5266M : Machine 4 := unpackMachine4 1189467477
noncomputable def c5266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33433203370cd3337cfc0307c3000c0c3033f30c1
noncomputable def c5266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf3fe3ffbffec0fbc3e3ccbf3200f83fe
noncomputable def c5266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5266tl c5266tr
noncomputable def c5266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5266t⟩
theorem c5266tl_closed : every (GhostNGram.checkLocal c5266M c5266S 1) c5266tl.values = true := by
  decide +kernel
theorem c5266tr_closed : every (GhostNGram.checkLocal c5266M c5266S 1) c5266tr.values = true := by
  decide +kernel
theorem c5266t_closed : every (GhostNGram.checkLocal c5266M c5266S 1) c5266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5266tl c5266tr (by decide +kernel) c5266tl_closed c5266tr_closed
noncomputable def c5266 : VerifiedNonhalting4 := ⟨c5266M,
  GhostNGram.check_neverHalts c5266M c5266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5266t_closed)⟩
noncomputable def c5267M : Machine 4 := unpackMachine4 1189507477
noncomputable def c5267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd3337ccdfff3cfc3ff00c1f0f0ff0ffc0cf000c3c30f3c0cfc
noncomputable def c5267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3fffbcfe0ffbc33fcf833e3cf8332ff37c32f0f8cfe
noncomputable def c5267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5267tl c5267tr
noncomputable def c5267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5267t⟩
theorem c5267tl_closed : every (GhostNGram.checkLocal c5267M c5267S 1) c5267tl.values = true := by
  decide +kernel
theorem c5267tr_closed : every (GhostNGram.checkLocal c5267M c5267S 1) c5267tr.values = true := by
  decide +kernel
theorem c5267t_closed : every (GhostNGram.checkLocal c5267M c5267S 1) c5267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5267tl c5267tr (by decide +kernel) c5267tl_closed c5267tr_closed
noncomputable def c5267 : VerifiedNonhalting4 := ⟨c5267M,
  GhostNGram.check_neverHalts c5267M c5267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5267t_closed)⟩
noncomputable def c5268M : Machine 4 := unpackMachine4 1189531477
noncomputable def c5268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ffbc3333f8332f0fbcfef3f40c133f7c3c00c3c3033f3c32
noncomputable def c5268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5268t⟩
theorem c5268t_closed : every (GhostNGram.checkLocal c5268M c5268S 1) c5268t.values = true := by
  decide +kernel
noncomputable def c5268 : VerifiedNonhalting4 := ⟨c5268M,
  GhostNGram.check_neverHalts c5268M c5268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5268t_closed)⟩
noncomputable def c5269M : Machine 4 := unpackMachine4 1189539477
noncomputable def c5269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe33ccc3ef3f4332f0f80c1f0f4cfc00c3c30f004cfd
noncomputable def c5269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5269t⟩
theorem c5269t_closed : every (GhostNGram.checkLocal c5269M c5269S 1) c5269t.values = true := by
  decide +kernel
noncomputable def c5269 : VerifiedNonhalting4 := ⟨c5269M,
  GhostNGram.check_neverHalts c5269M c5269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5269t_closed)⟩
noncomputable def c5270M : Machine 4 := unpackMachine4 1189547477
noncomputable def c5270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc332f0f83fe0304cfd00c3c3033f3cfd
noncomputable def c5270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5270t⟩
theorem c5270t_closed : every (GhostNGram.checkLocal c5270M c5270S 1) c5270t.values = true := by
  decide +kernel
noncomputable def c5270 : VerifiedNonhalting4 := ⟨c5270M,
  GhostNGram.check_neverHalts c5270M c5270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5270t_closed)⟩
noncomputable def c5271M : Machine 4 := unpackMachine4 1189571477
noncomputable def c5271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc0304cfc00c3c30f0f03fc
noncomputable def c5271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3fef0cccfef0c8332f0fbcfe
noncomputable def c5271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5271tl c5271tr
noncomputable def c5271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5271t⟩
theorem c5271tl_closed : every (GhostNGram.checkLocal c5271M c5271S 1) c5271tl.values = true := by
  decide +kernel
theorem c5271tr_closed : every (GhostNGram.checkLocal c5271M c5271S 1) c5271tr.values = true := by
  decide +kernel
theorem c5271t_closed : every (GhostNGram.checkLocal c5271M c5271S 1) c5271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5271tl c5271tr (by decide +kernel) c5271tl_closed c5271tr_closed
noncomputable def c5271 : VerifiedNonhalting4 := ⟨c5271M,
  GhostNGram.check_neverHalts c5271M c5271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5271t_closed)⟩
noncomputable def c5272M : Machine 4 := unpackMachine4 1189579477
noncomputable def c5272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03043c133f7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c5272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc3fefffbc33f0f8cfefff7c320ccbcfe
noncomputable def c5272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5272tl c5272tr
noncomputable def c5272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5272t⟩
theorem c5272tl_closed : every (GhostNGram.checkLocal c5272M c5272S 1) c5272tl.values = true := by
  decide +kernel
theorem c5272tr_closed : every (GhostNGram.checkLocal c5272M c5272S 1) c5272tr.values = true := by
  decide +kernel
theorem c5272t_closed : every (GhostNGram.checkLocal c5272M c5272S 1) c5272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5272tl c5272tr (by decide +kernel) c5272tl_closed c5272tr_closed
noncomputable def c5272 : VerifiedNonhalting4 := ⟨c5272M,
  GhostNGram.check_neverHalts c5272M c5272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5272t_closed)⟩
noncomputable def c5273M : Machine 4 := unpackMachine4 1189587477
noncomputable def c5273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe33cc3fe0ccbc3e3ff80c133f4cfc00c3c30f3f3cfd
noncomputable def c5273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5273t⟩
theorem c5273t_closed : every (GhostNGram.checkLocal c5273M c5273S 1) c5273t.values = true := by
  decide +kernel
noncomputable def c5273 : VerifiedNonhalting4 := ⟨c5273M,
  GhostNGram.check_neverHalts c5273M c5273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5273t_closed)⟩
noncomputable def c5274M : Machine 4 := unpackMachine4 3749443497
noncomputable def c5274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc0f0ff8cfef3fbc33f0c80c130c8cfc00c3c3cc004332
noncomputable def c5274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5274t⟩
theorem c5274t_closed : every (GhostNGram.checkLocal c5274M c5274S 1) c5274t.values = true := by
  decide +kernel
noncomputable def c5274 : VerifiedNonhalting4 := ⟨c5274M,
  GhostNGram.check_neverHalts c5274M c5274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5274t_closed)⟩
noncomputable def c5275M : Machine 4 := unpackMachine4 5029443497
noncomputable def c5275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32c0c8332cccbcfc0307c3c00c0c3c33f30c1
noncomputable def c5275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfc0f30cfc3333cf3fe3ffbcfec3f8cfe0ffbffe
noncomputable def c5275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c5275tl c5275tr
noncomputable def c5275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5275t⟩
theorem c5275tl_closed : every (GhostNGram.checkLocal c5275M c5275S 1) c5275tl.values = true := by
  decide +kernel
theorem c5275tr_closed : every (GhostNGram.checkLocal c5275M c5275S 1) c5275tr.values = true := by
  decide +kernel
theorem c5275t_closed : every (GhostNGram.checkLocal c5275M c5275S 1) c5275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c5275tl c5275tr (by decide +kernel) c5275tl_closed c5275tr_closed
noncomputable def c5275 : VerifiedNonhalting4 := ⟨c5275M,
  GhostNGram.check_neverHalts c5275M c5275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5275t_closed)⟩
noncomputable def c5276M : Machine 4 := unpackMachine4 17829443497
noncomputable def c5276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3ff3f83fef0cfc320cc8cfc00c3c3c0304cfe
noncomputable def c5276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5276t⟩
theorem c5276t_closed : every (GhostNGram.checkLocal c5276M c5276S 1) c5276t.values = true := by
  decide +kernel
noncomputable def c5276 : VerifiedNonhalting4 := ⟨c5276M,
  GhostNGram.check_neverHalts c5276M c5276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5276t_closed)⟩
noncomputable def c5277M : Machine 4 := unpackMachine4 2469443597
noncomputable def c5277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff33fc3ff30fc00c303c03f0cfc
noncomputable def c5277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3c3f30fc83fe33ccff3
noncomputable def c5277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5277tl c5277tr
noncomputable def c5277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5277t⟩
theorem c5277tl_closed : every (GhostNGram.checkLocal c5277M c5277S 1) c5277tl.values = true := by
  decide +kernel
theorem c5277tr_closed : every (GhostNGram.checkLocal c5277M c5277S 1) c5277tr.values = true := by
  decide +kernel
theorem c5277t_closed : every (GhostNGram.checkLocal c5277M c5277S 1) c5277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5277tl c5277tr (by decide +kernel) c5277tl_closed c5277tr_closed
noncomputable def c5277 : VerifiedNonhalting4 := ⟨c5277M,
  GhostNGram.check_neverHalts c5277M c5277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5277t_closed)⟩
noncomputable def c5278M : Machine 4 := unpackMachine4 1192651277
noncomputable def c5278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f3200c8ccdf334332f3070c1330700c00c30300304c0d
noncomputable def c5278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfffecff8ffe30cc0fec3f8f3e0cfb33efcf83fe
noncomputable def c5278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c5278tl c5278tr
noncomputable def c5278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5278t⟩
theorem c5278tl_closed : every (GhostNGram.checkLocal c5278M c5278S 1) c5278tl.values = true := by
  decide +kernel
theorem c5278tr_closed : every (GhostNGram.checkLocal c5278M c5278S 1) c5278tr.values = true := by
  decide +kernel
theorem c5278t_closed : every (GhostNGram.checkLocal c5278M c5278S 1) c5278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c5278tl c5278tr (by decide +kernel) c5278tl_closed c5278tr_closed
noncomputable def c5278 : VerifiedNonhalting4 := ⟨c5278M,
  GhostNGram.check_neverHalts c5278M c5278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5278t_closed)⟩
noncomputable def c5279M : Machine 4 := unpackMachine4 1192651397
noncomputable def c5279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333cc0fe0cc833e0ff8cc1303700c00c30300304ccd
noncomputable def c5279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5279t⟩
theorem c5279t_closed : every (GhostNGram.checkLocal c5279M c5279S 1) c5279t.values = true := by
  decide +kernel
noncomputable def c5279 : VerifiedNonhalting4 := ⟨c5279M,
  GhostNGram.check_neverHalts c5279M c5279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5279t_closed)⟩
noncomputable def c5280M : Machine 4 := unpackMachine4 1192651477
noncomputable def c5280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f3230c8ccdf334332f3070c1330703c00c30300307c0d
noncomputable def c5280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfffecff8ffef0cccfef3f8f3e0cfb33efcf83fe
noncomputable def c5280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c5280tl c5280tr
noncomputable def c5280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5280t⟩
theorem c5280tl_closed : every (GhostNGram.checkLocal c5280M c5280S 1) c5280tl.values = true := by
  decide +kernel
theorem c5280tr_closed : every (GhostNGram.checkLocal c5280M c5280S 1) c5280tr.values = true := by
  decide +kernel
theorem c5280t_closed : every (GhostNGram.checkLocal c5280M c5280S 1) c5280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c5280tl c5280tr (by decide +kernel) c5280tl_closed c5280tr_closed
noncomputable def c5280 : VerifiedNonhalting4 := ⟨c5280M,
  GhostNGram.check_neverHalts c5280M c5280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5280t_closed)⟩
noncomputable def c5281M : Machine 4 := unpackMachine4 1192651497
noncomputable def c5281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccbccd3034ccd0ccb0c1330703c00c30300307cc1
noncomputable def c5281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfffecff8ffe30cc0fec3f8f3e0cfb33efcf83fe
noncomputable def c5281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c5281tl c5281tr
noncomputable def c5281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5281t⟩
theorem c5281tl_closed : every (GhostNGram.checkLocal c5281M c5281S 1) c5281tl.values = true := by
  decide +kernel
theorem c5281tr_closed : every (GhostNGram.checkLocal c5281M c5281S 1) c5281tr.values = true := by
  decide +kernel
theorem c5281t_closed : every (GhostNGram.checkLocal c5281M c5281S 1) c5281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c5281tl c5281tr (by decide +kernel) c5281tl_closed c5281tr_closed
noncomputable def c5281 : VerifiedNonhalting4 := ⟨c5281M,
  GhostNGram.check_neverHalts c5281M c5281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5281t_closed)⟩
noncomputable def c5282M : Machine 4 := unpackMachine4 1192651597
noncomputable def c5282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc83fe0304030c0f0ccd
noncomputable def c5282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5282t⟩
theorem c5282t_closed : every (GhostNGram.checkLocal c5282M c5282S 1) c5282t.values = true := by
  decide +kernel
noncomputable def c5282 : VerifiedNonhalting4 := ⟨c5282M,
  GhostNGram.check_neverHalts c5282M c5282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5282t_closed)⟩
noncomputable def c5283M : Machine 4 := unpackMachine4 1192667217
noncomputable def c5283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32f334332cccb0c100c0c010304ccd
noncomputable def c5283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfffe33cf3fe00fb03e0ff8ffe
noncomputable def c5283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c5283tl c5283tr
noncomputable def c5283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5283t⟩
theorem c5283tl_closed : every (GhostNGram.checkLocal c5283M c5283S 1) c5283tl.values = true := by
  decide +kernel
theorem c5283tr_closed : every (GhostNGram.checkLocal c5283M c5283S 1) c5283tr.values = true := by
  decide +kernel
theorem c5283t_closed : every (GhostNGram.checkLocal c5283M c5283S 1) c5283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c5283tl c5283tr (by decide +kernel) c5283tl_closed c5283tr_closed
noncomputable def c5283 : VerifiedNonhalting4 := ⟨c5283M,
  GhostNGram.check_neverHalts c5283M c5283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5283t_closed)⟩
noncomputable def c5284M : Machine 4 := unpackMachine4 2472675217
noncomputable def c5284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccf3f3ccffe0ffb3fefff8f320ccb332333403003070c1f337f32
noncomputable def c5284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5284t⟩
theorem c5284t_closed : every (GhostNGram.checkLocal c5284M c5284S 1) c5284t.values = true := by
  decide +kernel
noncomputable def c5284 : VerifiedNonhalting4 := ⟨c5284M,
  GhostNGram.check_neverHalts c5284M c5284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5284t_closed)⟩
noncomputable def c5285M : Machine 4 := unpackMachine4 8872675217
noncomputable def c5285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c3fe33cc00f0334ccd00c0c300304332
noncomputable def c5285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5285t⟩
theorem c5285t_closed : every (GhostNGram.checkLocal c5285M c5285S 1) c5285t.values = true := by
  decide +kernel
noncomputable def c5285 : VerifiedNonhalting4 := ⟨c5285M,
  GhostNGram.check_neverHalts c5285M c5285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5285t_closed)⟩
noncomputable def c5286M : Machine 4 := unpackMachine4 15272675217
noncomputable def c5286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8ccdf334332c3040cd00c0c3003070cd
noncomputable def c5286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fcffefcc83fecffbffe
noncomputable def c5286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5286tl c5286tr
noncomputable def c5286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5286t⟩
theorem c5286tl_closed : every (GhostNGram.checkLocal c5286M c5286S 1) c5286tl.values = true := by
  decide +kernel
theorem c5286tr_closed : every (GhostNGram.checkLocal c5286M c5286S 1) c5286tr.values = true := by
  decide +kernel
theorem c5286t_closed : every (GhostNGram.checkLocal c5286M c5286S 1) c5286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5286tl c5286tr (by decide +kernel) c5286tl_closed c5286tr_closed
noncomputable def c5286 : VerifiedNonhalting4 := ⟨c5286M,
  GhostNGram.check_neverHalts c5286M c5286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5286t_closed)⟩
noncomputable def c5287M : Machine 4 := unpackMachine4 21672675217
noncomputable def c5287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0f04ccd0f34ff000c0cf00fc00c1
noncomputable def c5287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f0ff8cf33fcc0ff
noncomputable def c5287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5287tl c5287tr
noncomputable def c5287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5287t⟩
theorem c5287tl_closed : every (GhostNGram.checkLocal c5287M c5287S 1) c5287tl.values = true := by
  decide +kernel
theorem c5287tr_closed : every (GhostNGram.checkLocal c5287M c5287S 1) c5287tr.values = true := by
  decide +kernel
theorem c5287t_closed : every (GhostNGram.checkLocal c5287M c5287S 1) c5287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5287tl c5287tr (by decide +kernel) c5287tl_closed c5287tr_closed
noncomputable def c5287 : VerifiedNonhalting4 := ⟨c5287M,
  GhostNGram.check_neverHalts c5287M c5287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5287t_closed)⟩
noncomputable def c5288M : Machine 4 := unpackMachine4 15272715217
noncomputable def c5288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf37ff00304ccd33c3cf000c3c30fcc0ff0
noncomputable def c5288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3fccc3f0cfc3330cc80f20ff8cf3
noncomputable def c5288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5288tl c5288tr
noncomputable def c5288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5288t⟩
theorem c5288tl_closed : every (GhostNGram.checkLocal c5288M c5288S 1) c5288tl.values = true := by
  decide +kernel
theorem c5288tr_closed : every (GhostNGram.checkLocal c5288M c5288S 1) c5288tr.values = true := by
  decide +kernel
theorem c5288t_closed : every (GhostNGram.checkLocal c5288M c5288S 1) c5288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5288tl c5288tr (by decide +kernel) c5288tl_closed c5288tr_closed
noncomputable def c5288 : VerifiedNonhalting4 := ⟨c5288M,
  GhostNGram.check_neverHalts c5288M c5288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5288t_closed)⟩
noncomputable def c5289M : Machine 4 := unpackMachine4 1192731277
noncomputable def c5289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc8cfdf3f703203070c100c3c30f030c3d
noncomputable def c5289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfffe30cccf30ffb3fefcc80fec3f8ffe
noncomputable def c5289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5289tl c5289tr
noncomputable def c5289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5289t⟩
theorem c5289tl_closed : every (GhostNGram.checkLocal c5289M c5289S 1) c5289tl.values = true := by
  decide +kernel
theorem c5289tr_closed : every (GhostNGram.checkLocal c5289M c5289S 1) c5289tr.values = true := by
  decide +kernel
theorem c5289t_closed : every (GhostNGram.checkLocal c5289M c5289S 1) c5289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5289tl c5289tr (by decide +kernel) c5289tl_closed c5289tr_closed
noncomputable def c5289 : VerifiedNonhalting4 := ⟨c5289M,
  GhostNGram.check_neverHalts c5289M c5289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5289t_closed)⟩
noncomputable def c5290M : Machine 4 := unpackMachine4 1192731477
noncomputable def c5290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3f3f833233f83fef3f7c3d33f7c3c00c3c300307c32
noncomputable def c5290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5290t⟩
theorem c5290t_closed : every (GhostNGram.checkLocal c5290M c5290S 1) c5290t.values = true := by
  decide +kernel
noncomputable def c5290 : VerifiedNonhalting4 := ⟨c5290M,
  GhostNGram.check_neverHalts c5290M c5290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5290t_closed)⟩
noncomputable def c5291M : Machine 4 := unpackMachine4 1192731497
noncomputable def c5291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cfcfe0cc8cfe0ffbc3d33f7c3c00c3c300307cfd
noncomputable def c5291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5291t⟩
theorem c5291t_closed : every (GhostNGram.checkLocal c5291M c5291S 1) c5291t.values = true := by
  decide +kernel
noncomputable def c5291 : VerifiedNonhalting4 := ⟨c5291M,
  GhostNGram.check_neverHalts c5291M c5291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5291t_closed)⟩
noncomputable def c5292M : Machine 4 := unpackMachine4 1192747217
noncomputable def c5292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf330fbc3e0ff8cfd00c3c010304332
noncomputable def c5292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5292t⟩
theorem c5292t_closed : every (GhostNGram.checkLocal c5292M c5292S 1) c5292t.values = true := by
  decide +kernel
noncomputable def c5292 : VerifiedNonhalting4 := ⟨c5292M,
  GhostNGram.check_neverHalts c5292M c5292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5292t_closed)⟩
noncomputable def c5293M : Machine 4 := unpackMachine4 2472755217
noncomputable def c5293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f03ff3e0cf8f3e0ffbcc133f40c100c30303304332
noncomputable def c5293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5293t⟩
theorem c5293t_closed : every (GhostNGram.checkLocal c5293M c5293S 1) c5293t.values = true := by
  decide +kernel
noncomputable def c5293 : VerifiedNonhalting4 := ⟨c5293M,
  GhostNGram.check_neverHalts c5293M c5293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5293t_closed)⟩
noncomputable def c5294M : Machine 4 := unpackMachine4 15272755217
noncomputable def c5294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0cc83fe33cccfd00c3c300307cfd
noncomputable def c5294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5294t⟩
theorem c5294t_closed : every (GhostNGram.checkLocal c5294M c5294S 1) c5294t.values = true := by
  decide +kernel
noncomputable def c5294 : VerifiedNonhalting4 := ⟨c5294M,
  GhostNGram.check_neverHalts c5294M c5294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5294t_closed)⟩
noncomputable def c5295M : Machine 4 := unpackMachine4 1195843217
noncomputable def c5295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfcfe0ffbc330ccbc3e00c00c1f0c8cfe
noncomputable def c5295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5295t⟩
theorem c5295t_closed : every (GhostNGram.checkLocal c5295M c5295S 1) c5295t.values = true := by
  decide +kernel
noncomputable def c5295 : VerifiedNonhalting4 := ⟨c5295M,
  GhostNGram.check_neverHalts c5295M c5295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5295t_closed)⟩
noncomputable def c5296M : Machine 4 := unpackMachine4 2479043257
noncomputable def c5296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33e3ccbf320cc8032c0cb33233040c1c30700c00c30300007cc1
noncomputable def c5296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff3ccc3333ccc0f3ff83fecff80fe3cfbf3ec3fbffe
noncomputable def c5296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c5296tl c5296tr
noncomputable def c5296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5296t⟩
theorem c5296tl_closed : every (GhostNGram.checkLocal c5296M c5296S 1) c5296tl.values = true := by
  decide +kernel
theorem c5296tr_closed : every (GhostNGram.checkLocal c5296M c5296S 1) c5296tr.values = true := by
  decide +kernel
theorem c5296t_closed : every (GhostNGram.checkLocal c5296M c5296S 1) c5296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c5296tl c5296tr (by decide +kernel) c5296tl_closed c5296tr_closed
noncomputable def c5296 : VerifiedNonhalting4 := ⟨c5296M,
  GhostNGram.check_neverHalts c5296M c5296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5296t_closed)⟩
noncomputable def c5297M : Machine 4 := unpackMachine4 2479043457
noncomputable def c5297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33e00fb03e3cc8332cccbf3233040c1c30703c00c30303007cc1
noncomputable def c5297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff3ccc3333ccc0f3ff83fecff80fe3cfbf3ec3fbffe
noncomputable def c5297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c5297tl c5297tr
noncomputable def c5297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5297t⟩
theorem c5297tl_closed : every (GhostNGram.checkLocal c5297M c5297S 1) c5297tl.values = true := by
  decide +kernel
theorem c5297tr_closed : every (GhostNGram.checkLocal c5297M c5297S 1) c5297tr.values = true := by
  decide +kernel
theorem c5297t_closed : every (GhostNGram.checkLocal c5297M c5297S 1) c5297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c5297tl c5297tr (by decide +kernel) c5297tl_closed c5297tr_closed
noncomputable def c5297 : VerifiedNonhalting4 := ⟨c5297M,
  GhostNGram.check_neverHalts c5297M c5297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5297t_closed)⟩
noncomputable def c5298M : Machine 4 := unpackMachine4 3759051217
noncomputable def c5298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fcf3333fffecff8ffe33cff32ccc8f32c03403003070c10cc83fe
noncomputable def c5298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5298t⟩
theorem c5298t_closed : every (GhostNGram.checkLocal c5298M c5298S 1) c5298t.values = true := by
  decide +kernel
noncomputable def c5298 : VerifiedNonhalting4 := ⟨c5298M,
  GhostNGram.check_neverHalts c5298M c5298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5298t_closed)⟩
noncomputable def c5299M : Machine 4 := unpackMachine4 3759091217
noncomputable def c5299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3333c0cd0cc83fe030700d00c0c300cc330d
noncomputable def c5299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5299t⟩
theorem c5299t_closed : every (GhostNGram.checkLocal c5299M c5299S 1) c5299t.values = true := by
  decide +kernel
noncomputable def c5299 : VerifiedNonhalting4 := ⟨c5299M,
  GhostNGram.check_neverHalts c5299M c5299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5299t_closed)⟩
noncomputable def c5300M : Machine 4 := unpackMachine4 3759171217
noncomputable def c5300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333c3fecff433233cf0fd0f0703d3fc003033c03f003043fd
noncomputable def c5300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5300t⟩
theorem c5300t_closed : every (GhostNGram.checkLocal c5300M c5300S 1) c5300t.values = true := by
  decide +kernel
noncomputable def c5300 : VerifiedNonhalting4 := ⟨c5300M,
  GhostNGram.check_neverHalts c5300M c5300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5300t_closed)⟩
noncomputable def c5301M : Machine 4 := unpackMachine4 15279043237
noncomputable def c5301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfbcc10cc80c100c3030f030cc1
noncomputable def c5301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcf333ffffefcf83fe3ff8cf3
noncomputable def c5301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c5301tl c5301tr
noncomputable def c5301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5301t⟩
theorem c5301tl_closed : every (GhostNGram.checkLocal c5301M c5301S 1) c5301tl.values = true := by
  decide +kernel
theorem c5301tr_closed : every (GhostNGram.checkLocal c5301M c5301S 1) c5301tr.values = true := by
  decide +kernel
theorem c5301t_closed : every (GhostNGram.checkLocal c5301M c5301S 1) c5301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c5301tl c5301tr (by decide +kernel) c5301tl_closed c5301tr_closed
noncomputable def c5301 : VerifiedNonhalting4 := ⟨c5301M,
  GhostNGram.check_neverHalts c5301M c5301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5301t_closed)⟩
noncomputable def c5302M : Machine 4 := unpackMachine4 15279043337
noncomputable def c5302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cc83fe33cfc0c00c000c30300c1
noncomputable def c5302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5302t⟩
theorem c5302t_closed : every (GhostNGram.checkLocal c5302M c5302S 1) c5302t.values = true := by
  decide +kernel
noncomputable def c5302 : VerifiedNonhalting4 := ⟨c5302M,
  GhostNGram.check_neverHalts c5302M c5302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5302t_closed)⟩
noncomputable def c5303M : Machine 4 := unpackMachine4 15279043537
noncomputable def c5303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fc3fe0f0433233cfffc0ff0ffc33f00300fc3c3cf3f00c1
noncomputable def c5303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5303t⟩
theorem c5303t_closed : every (GhostNGram.checkLocal c5303M c5303S 1) c5303t.values = true := by
  decide +kernel
noncomputable def c5303 : VerifiedNonhalting4 := ⟨c5303M,
  GhostNGram.check_neverHalts c5303M c5303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5303t_closed)⟩
noncomputable def c5304M : Machine 4 := unpackMachine4 15279043597
noncomputable def c5304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0ff8cf30304030f0f0332
noncomputable def c5304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5304t⟩
theorem c5304t_closed : every (GhostNGram.checkLocal c5304M c5304S 1) c5304t.values = true := by
  decide +kernel
noncomputable def c5304 : VerifiedNonhalting4 := ⟨c5304M,
  GhostNGram.check_neverHalts c5304M c5304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5304t_closed)⟩
noncomputable def c5305M : Machine 4 := unpackMachine4 16559051217
noncomputable def c5305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfbc0d0cc8cc100c30300307cc1
noncomputable def c5305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcf333ffffefcf83fe3ff8cf3
noncomputable def c5305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c5305tl c5305tr
noncomputable def c5305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5305t⟩
theorem c5305tl_closed : every (GhostNGram.checkLocal c5305M c5305S 1) c5305tl.values = true := by
  decide +kernel
theorem c5305tr_closed : every (GhostNGram.checkLocal c5305M c5305S 1) c5305tr.values = true := by
  decide +kernel
theorem c5305t_closed : every (GhostNGram.checkLocal c5305M c5305S 1) c5305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c5305tl c5305tr (by decide +kernel) c5305tl_closed c5305tr_closed
noncomputable def c5305 : VerifiedNonhalting4 := ⟨c5305M,
  GhostNGram.check_neverHalts c5305M c5305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5305t_closed)⟩
noncomputable def c5306M : Machine 4 := unpackMachine4 3771891217
noncomputable def c5306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700dcc34f3000c0c300cc00c1
noncomputable def c5306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333c3fecf343320fc8cf3
noncomputable def c5306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c5306tl c5306tr
noncomputable def c5306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5306t⟩
theorem c5306tl_closed : every (GhostNGram.checkLocal c5306M c5306S 1) c5306tl.values = true := by
  decide +kernel
theorem c5306tr_closed : every (GhostNGram.checkLocal c5306M c5306S 1) c5306tr.values = true := by
  decide +kernel
theorem c5306t_closed : every (GhostNGram.checkLocal c5306M c5306S 1) c5306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c5306tl c5306tr (by decide +kernel) c5306tl_closed c5306tr_closed
noncomputable def c5306 : VerifiedNonhalting4 := ⟨c5306M,
  GhostNGram.check_neverHalts c5306M c5306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5306t_closed)⟩
noncomputable def c5307M : Machine 4 := unpackMachine4 3771971217
noncomputable def c5307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f43c1c0f4ff000c0cf00fc00c1
noncomputable def c5307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333c3fecff43320fc8cf3
noncomputable def c5307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5307tl c5307tr
noncomputable def c5307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5307t⟩
theorem c5307tl_closed : every (GhostNGram.checkLocal c5307M c5307S 1) c5307tl.values = true := by
  decide +kernel
theorem c5307tr_closed : every (GhostNGram.checkLocal c5307M c5307S 1) c5307tr.values = true := by
  decide +kernel
theorem c5307t_closed : every (GhostNGram.checkLocal c5307M c5307S 1) c5307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5307tl c5307tr (by decide +kernel) c5307tl_closed c5307tr_closed
noncomputable def c5307 : VerifiedNonhalting4 := ⟨c5307M,
  GhostNGram.check_neverHalts c5307M c5307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5307t_closed)⟩
noncomputable def c5308M : Machine 4 := unpackMachine4 15291843237
noncomputable def c5308tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303ccf0f33f0ccf0330f0cc00f33c00c00330000c000c30030c003300cc
noncomputable def c5308tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3323ccc80332c0307c0c1c0cc8ffccfff330fccfcf300fccf3f3000c1
noncomputable def c5308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c5308tll c5308tlr
noncomputable def c5308trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffef3ffbf3fef0ff8f3fe03ffbfff200ffbcff203fcb0ff23ffcb03fe
noncomputable def c5308trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffffffffccffff3ff0ffff30f3fc3cffffecfff8fffe0c3cc33ff
noncomputable def c5308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c5308trl c5308trr
noncomputable def c5308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c5308tl c5308tr
noncomputable def c5308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c5308t⟩
theorem c5308tll_closed : every (GhostNGram.checkLocal c5308M c5308S 2) c5308tll.values = true := by
  decide +kernel
theorem c5308tlr_closed : every (GhostNGram.checkLocal c5308M c5308S 2) c5308tlr.values = true := by
  decide +kernel
theorem c5308tl_closed : every (GhostNGram.checkLocal c5308M c5308S 2) c5308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c5308tll c5308tlr (by decide +kernel) c5308tll_closed c5308tlr_closed
theorem c5308trl_closed : every (GhostNGram.checkLocal c5308M c5308S 2) c5308trl.values = true := by
  decide +kernel
theorem c5308trr_closed : every (GhostNGram.checkLocal c5308M c5308S 2) c5308trr.values = true := by
  decide +kernel
theorem c5308tr_closed : every (GhostNGram.checkLocal c5308M c5308S 2) c5308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c5308trl c5308trr (by decide +kernel) c5308trl_closed c5308trr_closed
theorem c5308t_closed : every (GhostNGram.checkLocal c5308M c5308S 2) c5308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c5308tl c5308tr (by decide +kernel) c5308tl_closed c5308tr_closed
noncomputable def c5308 : VerifiedNonhalting4 := ⟨c5308M,
  GhostNGram.check_neverHalts c5308M c5308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5308t_closed)⟩
noncomputable def c5309M : Machine 4 := unpackMachine4 15291843337
noncomputable def c5309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fc3fe0cc83f233cffccfc33cccf0300300030c0c3c300c1
noncomputable def c5309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5309t⟩
theorem c5309t_closed : every (GhostNGram.checkLocal c5309M c5309S 1) c5309t.values = true := by
  decide +kernel
noncomputable def c5309 : VerifiedNonhalting4 := ⟨c5309M,
  GhostNGram.check_neverHalts c5309M c5309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5309t_closed)⟩
noncomputable def c5310M : Machine 4 := unpackMachine4 15291843377
noncomputable def c5310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fc3fe3cf80fe33cc3f20304332f330030f033f0cff30c3e
noncomputable def c5310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5310t⟩
theorem c5310t_closed : every (GhostNGram.checkLocal c5310M c5310S 1) c5310t.values = true := by
  decide +kernel
noncomputable def c5310 : VerifiedNonhalting4 := ⟨c5310M,
  GhostNGram.check_neverHalts c5310M c5310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5310t_closed)⟩
noncomputable def c5311M : Machine 4 := unpackMachine4 15291843477
noncomputable def c5311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef0c83320fcbffc00c3c3cf3f00c1
noncomputable def c5311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33ccff333ffffef3f83fe3ffbc33
noncomputable def c5311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5311tl c5311tr
noncomputable def c5311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5311t⟩
theorem c5311tl_closed : every (GhostNGram.checkLocal c5311M c5311S 1) c5311tl.values = true := by
  decide +kernel
theorem c5311tr_closed : every (GhostNGram.checkLocal c5311M c5311S 1) c5311tr.values = true := by
  decide +kernel
theorem c5311t_closed : every (GhostNGram.checkLocal c5311M c5311S 1) c5311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5311tl c5311tr (by decide +kernel) c5311tl_closed c5311tr_closed
noncomputable def c5311 : VerifiedNonhalting4 := ⟨c5311M,
  GhostNGram.check_neverHalts c5311M c5311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5311t_closed)⟩
noncomputable def c5312M : Machine 4 := unpackMachine4 15291843537
noncomputable def c5312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c03f0f0f3cfc
noncomputable def c5312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333fc3fe0f043320fc8cf3
noncomputable def c5312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c5312tl c5312tr
noncomputable def c5312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5312t⟩
theorem c5312tl_closed : every (GhostNGram.checkLocal c5312M c5312S 1) c5312tl.values = true := by
  decide +kernel
theorem c5312tr_closed : every (GhostNGram.checkLocal c5312M c5312S 1) c5312tr.values = true := by
  decide +kernel
theorem c5312t_closed : every (GhostNGram.checkLocal c5312M c5312S 1) c5312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c5312tl c5312tr (by decide +kernel) c5312tl_closed c5312tr_closed
noncomputable def c5312 : VerifiedNonhalting4 := ⟨c5312M,
  GhostNGram.check_neverHalts c5312M c5312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5312t_closed)⟩
noncomputable def c5313M : Machine 4 := unpackMachine4 15291843577
noncomputable def c5313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff33cc3fe3ff8ff30fc80c10ccbcfc00c3c3cfff0cfe
noncomputable def c5313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5313t⟩
theorem c5313t_closed : every (GhostNGram.checkLocal c5313M c5313S 1) c5313t.values = true := by
  decide +kernel
noncomputable def c5313 : VerifiedNonhalting4 := ⟨c5313M,
  GhostNGram.check_neverHalts c5313M c5313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5313t_closed)⟩
noncomputable def c5314M : Machine 4 := unpackMachine4 15291843597
noncomputable def c5314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff8cf33fcc0c10ccbcfc00c3c3cfff03f2
noncomputable def c5314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5314t⟩
theorem c5314t_closed : every (GhostNGram.checkLocal c5314M c5314S 1) c5314t.values = true := by
  decide +kernel
noncomputable def c5314 : VerifiedNonhalting4 := ⟨c5314M,
  GhostNGram.check_neverHalts c5314M c5314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5314t_closed)⟩
noncomputable def c5315M : Machine 4 := unpackMachine4 3775091217
noncomputable def c5315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc03730d0334f3000c0c300cc00c1
noncomputable def c5315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333ccf30cc83f20ff83f3
noncomputable def c5315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c5315tl c5315tr
noncomputable def c5315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5315t⟩
theorem c5315tl_closed : every (GhostNGram.checkLocal c5315M c5315S 1) c5315tl.values = true := by
  decide +kernel
theorem c5315tr_closed : every (GhostNGram.checkLocal c5315M c5315S 1) c5315tr.values = true := by
  decide +kernel
theorem c5315t_closed : every (GhostNGram.checkLocal c5315M c5315S 1) c5315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c5315tl c5315tr (by decide +kernel) c5315tl_closed c5315tr_closed
noncomputable def c5315 : VerifiedNonhalting4 := ⟨c5315M,
  GhostNGram.check_neverHalts c5315M c5315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5315t_closed)⟩
noncomputable def c5316M : Machine 4 := unpackMachine4 3775171217
noncomputable def c5316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f0703dc3f4ff000c0cf00fc00c1
noncomputable def c5316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333ccf30cc83f20ff83f3
noncomputable def c5316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c5316tl c5316tr
noncomputable def c5316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5316t⟩
theorem c5316tl_closed : every (GhostNGram.checkLocal c5316M c5316S 1) c5316tl.values = true := by
  decide +kernel
theorem c5316tr_closed : every (GhostNGram.checkLocal c5316M c5316S 1) c5316tr.values = true := by
  decide +kernel
theorem c5316t_closed : every (GhostNGram.checkLocal c5316M c5316S 1) c5316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c5316tl c5316tr (by decide +kernel) c5316tl_closed c5316tr_closed
noncomputable def c5316 : VerifiedNonhalting4 := ⟨c5316M,
  GhostNGram.check_neverHalts c5316M c5316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5316t_closed)⟩
noncomputable def c5317M : Machine 4 := unpackMachine4 8895043477
noncomputable def c5317tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f3cfcf3c3c00c033030f033c
noncomputable def c5317tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8ff2ffcbcf20ccbf3233c83f2
noncomputable def c5317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5317tll c5317tlr
noncomputable def c5317trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccf3f3cfc330ff8ffefffbf33
noncomputable def c5317trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccfffcfc0ffc3fccf
noncomputable def c5317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c5317trl c5317trr
noncomputable def c5317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c5317tl c5317tr
noncomputable def c5317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5317t⟩
theorem c5317tll_closed : every (GhostNGram.checkLocal c5317M c5317S 1) c5317tll.values = true := by
  decide +kernel
theorem c5317tlr_closed : every (GhostNGram.checkLocal c5317M c5317S 1) c5317tlr.values = true := by
  decide +kernel
theorem c5317tl_closed : every (GhostNGram.checkLocal c5317M c5317S 1) c5317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5317tll c5317tlr (by decide +kernel) c5317tll_closed c5317tlr_closed
theorem c5317trl_closed : every (GhostNGram.checkLocal c5317M c5317S 1) c5317trl.values = true := by
  decide +kernel
theorem c5317trr_closed : every (GhostNGram.checkLocal c5317M c5317S 1) c5317trr.values = true := by
  decide +kernel
theorem c5317tr_closed : every (GhostNGram.checkLocal c5317M c5317S 1) c5317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c5317trl c5317trr (by decide +kernel) c5317trl_closed c5317trr_closed
theorem c5317t_closed : every (GhostNGram.checkLocal c5317M c5317S 1) c5317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c5317tl c5317tr (by decide +kernel) c5317tl_closed c5317tr_closed
noncomputable def c5317 : VerifiedNonhalting4 := ⟨c5317M,
  GhostNGram.check_neverHalts c5317M c5317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5317t_closed)⟩
noncomputable def c5318M : Machine 4 := unpackMachine4 15295043237
noncomputable def c5318tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3330c3c33c0cc030c0c0c333f0c3c03f0ccc0030c0c033003c000c
noncomputable def c5318tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc1cf04fc1f3070c133043c1ff333cc3f33cccc330ccc0f300c1
noncomputable def c5318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c5318tll c5318tlr
noncomputable def c5318trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffecff8ffefcfb33e3cf83feffcb3f23fcbf32ccc8f320fc833e
noncomputable def c5318trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffffcf3f33fcfcf3c3cccf30fcc0ff
noncomputable def c5318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c5318trl c5318trr
noncomputable def c5318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5318tl c5318tr
noncomputable def c5318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c5318t⟩
theorem c5318tll_closed : every (GhostNGram.checkLocal c5318M c5318S 1) c5318tll.values = true := by
  decide +kernel
theorem c5318tlr_closed : every (GhostNGram.checkLocal c5318M c5318S 1) c5318tlr.values = true := by
  decide +kernel
theorem c5318tl_closed : every (GhostNGram.checkLocal c5318M c5318S 1) c5318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c5318tll c5318tlr (by decide +kernel) c5318tll_closed c5318tlr_closed
theorem c5318trl_closed : every (GhostNGram.checkLocal c5318M c5318S 1) c5318trl.values = true := by
  decide +kernel
theorem c5318trr_closed : every (GhostNGram.checkLocal c5318M c5318S 1) c5318trr.values = true := by
  decide +kernel
theorem c5318tr_closed : every (GhostNGram.checkLocal c5318M c5318S 1) c5318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c5318trl c5318trr (by decide +kernel) c5318trl_closed c5318trr_closed
theorem c5318t_closed : every (GhostNGram.checkLocal c5318M c5318S 1) c5318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5318tl c5318tr (by decide +kernel) c5318tl_closed c5318tr_closed
noncomputable def c5318 : VerifiedNonhalting4 := ⟨c5318M,
  GhostNGram.check_neverHalts c5318M c5318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5318t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
