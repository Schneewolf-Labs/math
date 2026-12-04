import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c3156M : Machine 4 := unpackMachine4 14511047377
noncomputable def c3156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccff00f8c3e300c0f100c8c0c00c000cf0303f2
noncomputable def c3156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3156t⟩
theorem c3156t_closed : every (GhostNGram.checkLocal c3156M c3156S 1) c3156t.values = true := by
  decide +kernel
noncomputable def c3156 : VerifiedNonhalting4 := ⟨c3156M,
  GhostNGram.check_neverHalts c3156M c3156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3156t_closed)⟩
noncomputable def c3157M : Machine 4 := unpackMachine4 14639047377
noncomputable def c3157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30fbc0303c4030f0303f2
noncomputable def c3157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3157t⟩
theorem c3157t_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157t.values = true := by
  decide +kernel
noncomputable def c3157 : VerifiedNonhalting4 := ⟨c3157M,
  GhostNGram.check_neverHalts c3157M c3157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3157t_closed)⟩
noncomputable def c3158M : Machine 4 := unpackMachine4 14959047377
noncomputable def c3158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30fbc3ef0cfc3200c3c0c03c43f2
noncomputable def c3158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3158t⟩
theorem c3158t_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158t.values = true := by
  decide +kernel
noncomputable def c3158 : VerifiedNonhalting4 := ⟨c3158M,
  GhostNGram.check_neverHalts c3158M c3158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3158t_closed)⟩
noncomputable def c3159M : Machine 4 := unpackMachine4 15023047377
noncomputable def c3159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3ef0cc3f200c3c0c03c4c3e
noncomputable def c3159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3159t⟩
theorem c3159t_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159t.values = true := by
  decide +kernel
noncomputable def c3159 : VerifiedNonhalting4 := ⟨c3159M,
  GhostNGram.check_neverHalts c3159M c3159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3159t_closed)⟩
noncomputable def c3160M : Machine 4 := unpackMachine4 15151047377
noncomputable def c3160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbfcc03c4332f3303cc00c3c0c3330fcc
noncomputable def c3160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3fcfff333fccf30cf8f3ef0cfcf3
noncomputable def c3160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3160tl c3160tr
noncomputable def c3160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3160t⟩
theorem c3160tl_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160tl.values = true := by
  decide +kernel
theorem c3160tr_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160tr.values = true := by
  decide +kernel
theorem c3160t_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3160tl c3160tr (by decide +kernel) c3160tl_closed c3160tr_closed
noncomputable def c3160 : VerifiedNonhalting4 := ⟨c3160M,
  GhostNGram.check_neverHalts c3160M c3160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3160t_closed)⟩
noncomputable def c3161M : Machine 4 := unpackMachine4 15343047377
noncomputable def c3161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30fbc3303c4030f0303f2
noncomputable def c3161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3161t⟩
theorem c3161t_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161t.values = true := by
  decide +kernel
noncomputable def c3161 : VerifiedNonhalting4 := ⟨c3161M,
  GhostNGram.check_neverHalts c3161M c3161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3161t_closed)⟩
noncomputable def c3162M : Machine 4 := unpackMachine4 14197447377
noncomputable def c3162tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330cfc333f0c033c0c03c30f000c3030ccc03f0
noncomputable def c3162tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7fcc03c4cf10f333ccc330cccf330fcc
noncomputable def c3162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c3162tll c3162tlr
noncomputable def c3162trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cf83f230fbc3e0cc8f32ffc4c32f0cbf32
noncomputable def c3162trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffcc33f0ffc3f00ff030ff8ffefff8cc3
noncomputable def c3162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3162trl c3162trr
noncomputable def c3162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3162tl c3162tr
noncomputable def c3162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3162t⟩
theorem c3162tll_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tll.values = true := by
  decide +kernel
theorem c3162tlr_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tlr.values = true := by
  decide +kernel
theorem c3162tl_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c3162tll c3162tlr (by decide +kernel) c3162tll_closed c3162tlr_closed
theorem c3162trl_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162trl.values = true := by
  decide +kernel
theorem c3162trr_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162trr.values = true := by
  decide +kernel
theorem c3162tr_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3162trl c3162trr (by decide +kernel) c3162trl_closed c3162trr_closed
theorem c3162t_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3162tl c3162tr (by decide +kernel) c3162tl_closed c3162tr_closed
noncomputable def c3162 : VerifiedNonhalting4 := ⟨c3162M,
  GhostNGram.check_neverHalts c3162M c3162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3162t_closed)⟩
noncomputable def c3163M : Machine 4 := unpackMachine4 14517447377
noncomputable def c3163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff3c0ccc330f83320fc8c0303c7f0c0333c0c00c000c0c30032
noncomputable def c3163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3163t⟩
theorem c3163t_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163t.values = true := by
  decide +kernel
noncomputable def c3163 : VerifiedNonhalting4 := ⟨c3163M,
  GhostNGram.check_neverHalts c3163M c3163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3163t_closed)⟩
noncomputable def c3164M : Machine 4 := unpackMachine4 14645447377
noncomputable def c3164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f333fcc03c7f0c00c00f0f0300cc
noncomputable def c3164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcfc333fcf3e0fc8c3e0cf8cc3
noncomputable def c3164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3164tl c3164tr
noncomputable def c3164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3164t⟩
theorem c3164tl_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tl.values = true := by
  decide +kernel
theorem c3164tr_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tr.values = true := by
  decide +kernel
theorem c3164t_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3164tl c3164tr (by decide +kernel) c3164tl_closed c3164tr_closed
noncomputable def c3164 : VerifiedNonhalting4 := ⟨c3164M,
  GhostNGram.check_neverHalts c3164M c3164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3164t_closed)⟩
noncomputable def c3165M : Machine 4 := unpackMachine4 14837447377
noncomputable def c3165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8c3e33cc0f100c3c0c0330332
noncomputable def c3165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3165t⟩
theorem c3165t_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165t.values = true := by
  decide +kernel
noncomputable def c3165 : VerifiedNonhalting4 := ⟨c3165M,
  GhostNGram.check_neverHalts c3165M c3165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3165t_closed)⟩
noncomputable def c3166M : Machine 4 := unpackMachine4 14965447377
noncomputable def c3166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc43323f33fcc03c40cc3333c0c00c00f0fc33ccc
noncomputable def c3166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffe33ccff33cfbf3e30fbc3e0cfbcfe
noncomputable def c3166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3166tl c3166tr
noncomputable def c3166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3166t⟩
theorem c3166tl_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tl.values = true := by
  decide +kernel
theorem c3166tr_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tr.values = true := by
  decide +kernel
theorem c3166t_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3166tl c3166tr (by decide +kernel) c3166tl_closed c3166tr_closed
noncomputable def c3166 : VerifiedNonhalting4 := ⟨c3166M,
  GhostNGram.check_neverHalts c3166M c3166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3166t_closed)⟩
noncomputable def c3167M : Machine 4 := unpackMachine4 15157447377
noncomputable def c3167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fcf3e0fc8c3e33cc0f10f33fcc0330030f033f0cf330332
noncomputable def c3167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3167t⟩
theorem c3167t_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167t.values = true := by
  decide +kernel
noncomputable def c3167 : VerifiedNonhalting4 := ⟨c3167M,
  GhostNGram.check_neverHalts c3167M c3167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3167t_closed)⟩
noncomputable def c3168M : Machine 4 := unpackMachine4 15285447377
noncomputable def c3168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f333fcc03c7f0c00c03f0f0300cc
noncomputable def c3168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333fc3fe0fc8c3e3cf8cf3
noncomputable def c3168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3168tl c3168tr
noncomputable def c3168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3168t⟩
theorem c3168tl_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168tl.values = true := by
  decide +kernel
theorem c3168tr_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168tr.values = true := by
  decide +kernel
theorem c3168t_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3168tl c3168tr (by decide +kernel) c3168tl_closed c3168tr_closed
noncomputable def c3168 : VerifiedNonhalting4 := ⟨c3168M,
  GhostNGram.check_neverHalts c3168M c3168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3168t_closed)⟩
noncomputable def c3169M : Machine 4 := unpackMachine4 15349447377
noncomputable def c3169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc3f33fccfc300cc00c00f0f030ccc
noncomputable def c3169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcff333fc3ff0cf8f3e0cc83f230f8cf3
noncomputable def c3169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3169tl c3169tr
noncomputable def c3169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3169t⟩
theorem c3169tl_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169tl.values = true := by
  decide +kernel
theorem c3169tr_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169tr.values = true := by
  decide +kernel
theorem c3169t_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3169tl c3169tr (by decide +kernel) c3169tl_closed c3169tr_closed
noncomputable def c3169 : VerifiedNonhalting4 := ⟨c3169M,
  GhostNGram.check_neverHalts c3169M c3169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3169t_closed)⟩
noncomputable def c3170M : Machine 4 := unpackMachine4 14136695377
noncomputable def c3170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03343f230fbf0c00c0330f0300f1
noncomputable def c3170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3170t⟩
theorem c3170t_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170t.values = true := by
  decide +kernel
noncomputable def c3170 : VerifiedNonhalting4 := ⟨c3170M,
  GhostNGram.check_neverHalts c3170M c3170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3170t_closed)⟩
noncomputable def c3171M : Machine 4 := unpackMachine4 14136775377
noncomputable def c3171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30f80fd0fc8f3e03c7cccff33c0c00c03f0fc303f1
noncomputable def c3171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3171t⟩
theorem c3171t_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171t.values = true := by
  decide +kernel
noncomputable def c3171 : VerifiedNonhalting4 := ⟨c3171M,
  GhostNGram.check_neverHalts c3171M c3171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3171t_closed)⟩
noncomputable def c3172M : Machine 4 := unpackMachine4 14139847377
noncomputable def c3172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30f80fe03c4030f0303f2
noncomputable def c3172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3172t⟩
theorem c3172t_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172t.values = true := by
  decide +kernel
noncomputable def c3172 : VerifiedNonhalting4 := ⟨c3172M,
  GhostNGram.check_neverHalts c3172M c3172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3172t_closed)⟩
noncomputable def c3173M : Machine 4 := unpackMachine4 14207047377
noncomputable def c3173tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc300cccc33c0c0c30f0cc0333f0003333000c3030c3c0c0c
noncomputable def c3173tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc32ffc7cf13fc403203c4fccff303cc3333ccccf30cf1
noncomputable def c3173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c3173tll c3173tlr
noncomputable def c3173trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc033ffbf3e0ffbffe0cf8c3ef0f83f23ccbf3200f8f3e
noncomputable def c3173trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3c33f0ccc3fc0c0c3f30ffc3
noncomputable def c3173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c3173trl c3173trr
noncomputable def c3173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3173tl c3173tr
noncomputable def c3173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3173t⟩
theorem c3173tll_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173tll.values = true := by
  decide +kernel
theorem c3173tlr_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173tlr.values = true := by
  decide +kernel
theorem c3173tl_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c3173tll c3173tlr (by decide +kernel) c3173tll_closed c3173tlr_closed
theorem c3173trl_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173trl.values = true := by
  decide +kernel
theorem c3173trr_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173trr.values = true := by
  decide +kernel
theorem c3173tr_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c3173trl c3173trr (by decide +kernel) c3173trl_closed c3173trr_closed
theorem c3173t_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3173tl c3173tr (by decide +kernel) c3173tl_closed c3173tr_closed
noncomputable def c3173 : VerifiedNonhalting4 := ⟨c3173M,
  GhostNGram.check_neverHalts c3173M c3173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3173t_closed)⟩
noncomputable def c3174M : Machine 4 := unpackMachine4 14335047377
noncomputable def c3174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e030c0ff03c43f200c0c0cf03003e
noncomputable def c3174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3174t⟩
theorem c3174t_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174t.values = true := by
  decide +kernel
noncomputable def c3174 : VerifiedNonhalting4 := ⟨c3174M,
  GhostNGram.check_neverHalts c3174M c3174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3174t_closed)⟩
noncomputable def c3175M : Machine 4 := unpackMachine4 14527047377
noncomputable def c3175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff33fcc3e0fc803e030cf0cfc30c0c00c0330f0300f1
noncomputable def c3175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3175t⟩
theorem c3175t_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175t.values = true := by
  decide +kernel
noncomputable def c3175 : VerifiedNonhalting4 := ⟨c3175M,
  GhostNGram.check_neverHalts c3175M c3175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3175t_closed)⟩
noncomputable def c3176M : Machine 4 := unpackMachine4 14655047377
noncomputable def c3176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff330c0ff0cf803e30f80c30ccbf0c03c7c0c00c0c0c3c303f2
noncomputable def c3176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3176t⟩
theorem c3176t_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176t.values = true := by
  decide +kernel
noncomputable def c3176 : VerifiedNonhalting4 := ⟨c3176M,
  GhostNGram.check_neverHalts c3176M c3176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3176t_closed)⟩
noncomputable def c3177M : Machine 4 := unpackMachine4 14719047377
noncomputable def c3177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fccff0c0cc3e000c0c30fcbf0c03c7c0c00c0c0c3c3003e
noncomputable def c3177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3177t⟩
theorem c3177t_closed : every (GhostNGram.checkLocal c3177M c3177S 1) c3177t.values = true := by
  decide +kernel
noncomputable def c3177 : VerifiedNonhalting4 := ⟨c3177M,
  GhostNGram.check_neverHalts c3177M c3177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3177t_closed)⟩
noncomputable def c3178M : Machine 4 := unpackMachine4 14847047377
noncomputable def c3178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03cc0ff03c43f200c0c0cf03003e
noncomputable def c3178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3178t⟩
theorem c3178t_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178t.values = true := by
  decide +kernel
noncomputable def c3178 : VerifiedNonhalting4 := ⟨c3178M,
  GhostNGram.check_neverHalts c3178M c3178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3178t_closed)⟩
noncomputable def c3179M : Machine 4 := unpackMachine4 14975047377
noncomputable def c3179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03cc0ff03c43f200c0c0cf03003e
noncomputable def c3179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3179t⟩
theorem c3179t_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179t.values = true := by
  decide +kernel
noncomputable def c3179 : VerifiedNonhalting4 := ⟨c3179M,
  GhostNGram.check_neverHalts c3179M c3179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3179t_closed)⟩
noncomputable def c3180M : Machine 4 := unpackMachine4 15167047377
noncomputable def c3180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fc33cccff33c0c00c03f03030f0c
noncomputable def c3180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fcf3e0fc803e30f80f3
noncomputable def c3180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3180tl c3180tr
noncomputable def c3180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3180t⟩
theorem c3180tl_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180tl.values = true := by
  decide +kernel
theorem c3180tr_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180tr.values = true := by
  decide +kernel
theorem c3180t_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3180tl c3180tr (by decide +kernel) c3180tl_closed c3180tr_closed
noncomputable def c3180 : VerifiedNonhalting4 := ⟨c3180M,
  GhostNGram.check_neverHalts c3180M c3180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3180t_closed)⟩
noncomputable def c3181M : Machine 4 := unpackMachine4 15231047377
noncomputable def c3181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cccff30f0c00c0c0cf033f0c
noncomputable def c3181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fcf3e0fc803e30f80f3
noncomputable def c3181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3181tl c3181tr
noncomputable def c3181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3181t⟩
theorem c3181tl_closed : every (GhostNGram.checkLocal c3181M c3181S 1) c3181tl.values = true := by
  decide +kernel
theorem c3181tr_closed : every (GhostNGram.checkLocal c3181M c3181S 1) c3181tr.values = true := by
  decide +kernel
theorem c3181t_closed : every (GhostNGram.checkLocal c3181M c3181S 1) c3181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3181tl c3181tr (by decide +kernel) c3181tl_closed c3181tr_closed
noncomputable def c3181 : VerifiedNonhalting4 := ⟨c3181M,
  GhostNGram.check_neverHalts c3181M c3181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3181t_closed)⟩
noncomputable def c3182M : Machine 4 := unpackMachine4 15295047377
noncomputable def c3182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03cc0ff03c43f200c0c0cf03003e
noncomputable def c3182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3182t⟩
theorem c3182t_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182t.values = true := by
  decide +kernel
noncomputable def c3182 : VerifiedNonhalting4 := ⟨c3182M,
  GhostNGram.check_neverHalts c3182M c3182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3182t_closed)⟩
noncomputable def c3183M : Machine 4 := unpackMachine4 15359047377
noncomputable def c3183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cccff30f0c00c0c0cf033f0c
noncomputable def c3183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fc0f300f8c3e3cf83f3
noncomputable def c3183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3183tl c3183tr
noncomputable def c3183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3183t⟩
theorem c3183tl_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183tl.values = true := by
  decide +kernel
theorem c3183tr_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183tr.values = true := by
  decide +kernel
theorem c3183t_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3183tl c3183tr (by decide +kernel) c3183tl_closed c3183tr_closed
noncomputable def c3183 : VerifiedNonhalting4 := ⟨c3183M,
  GhostNGram.check_neverHalts c3183M c3183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3183t_closed)⟩
noncomputable def c3184M : Machine 4 := unpackMachine4 14274255397
noncomputable def c3184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c4ccdf337c0c00c3c30c0300f1
noncomputable def c3184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fcc03cfc8ff2ffcbc03
noncomputable def c3184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3184tl c3184tr
noncomputable def c3184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3184t⟩
theorem c3184tl_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184tl.values = true := by
  decide +kernel
theorem c3184tr_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184tr.values = true := by
  decide +kernel
theorem c3184t_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3184tl c3184tr (by decide +kernel) c3184tl_closed c3184tr_closed
noncomputable def c3184 : VerifiedNonhalting4 := ⟨c3184M,
  GhostNGram.check_neverHalts c3184M c3184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3184t_closed)⟩
noncomputable def c3185M : Machine 4 := unpackMachine4 14466255397
noncomputable def c3185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff0fc8003300fc0c03c400c00c3c30c030ccd
noncomputable def c3185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3185t⟩
theorem c3185t_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185t.values = true := by
  decide +kernel
noncomputable def c3185 : VerifiedNonhalting4 := ⟨c3185M,
  GhostNGram.check_neverHalts c3185M c3185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3185t_closed)⟩
noncomputable def c3186M : Machine 4 := unpackMachine4 14530255397
noncomputable def c3186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fcccd0fc8c03f0300f100c3c30c03000d
noncomputable def c3186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3186t⟩
theorem c3186t_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186t.values = true := by
  decide +kernel
noncomputable def c3186 : VerifiedNonhalting4 := ⟨c3186M,
  GhostNGram.check_neverHalts c3186M c3186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3186t_closed)⟩
noncomputable def c3187M : Machine 4 := unpackMachine4 14914255397
noncomputable def c3187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff0cc3f230ccc3ff3340f1333700c00c3c30f033c32
noncomputable def c3187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3187t⟩
theorem c3187t_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187t.values = true := by
  decide +kernel
noncomputable def c3187 : VerifiedNonhalting4 := ⟨c3187M,
  GhostNGram.check_neverHalts c3187M c3187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3187t_closed)⟩
noncomputable def c3188M : Machine 4 := unpackMachine4 15106255397
noncomputable def c3188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ccf333f0cf03330c0333cf0ffc3f3000c3c3003c300c
noncomputable def c3188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3f0cccf333cfcfcd0fc83f1ff300f13334c33
noncomputable def c3188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c3188tl c3188tr
noncomputable def c3188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3188t⟩
theorem c3188tl_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tl.values = true := by
  decide +kernel
theorem c3188tr_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tr.values = true := by
  decide +kernel
theorem c3188t_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c3188tl c3188tr (by decide +kernel) c3188tl_closed c3188tr_closed
noncomputable def c3188 : VerifiedNonhalting4 := ⟨c3188M,
  GhostNGram.check_neverHalts c3188M c3188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3188t_closed)⟩
noncomputable def c3189M : Machine 4 := unpackMachine4 15170255397
noncomputable def c3189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc03333343f230cfc0c03c400c00c3c30c0300cd
noncomputable def c3189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3189t⟩
theorem c3189t_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189t.values = true := by
  decide +kernel
noncomputable def c3189 : VerifiedNonhalting4 := ⟨c3189M,
  GhostNGram.check_neverHalts c3189M c3189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3189t_closed)⟩
noncomputable def c3190M : Machine 4 := unpackMachine4 14085471397
noncomputable def c3190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ff00e3fcbff230fc3f23337ccd03c4030f0c3c0cc3c73f2
noncomputable def c3190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3190t⟩
theorem c3190t_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190t.values = true := by
  decide +kernel
noncomputable def c3190 : VerifiedNonhalting4 := ⟨c3190M,
  GhostNGram.check_neverHalts c3190M c3190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3190t_closed)⟩
noncomputable def c3191M : Machine 4 := unpackMachine4 14088671397
noncomputable def c3191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c3c4ccdf33403100c3c30f0300f1
noncomputable def c3191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffff20fcb3f23fcb00e
noncomputable def c3191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3191tl c3191tr
noncomputable def c3191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3191t⟩
theorem c3191tl_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191tl.values = true := by
  decide +kernel
theorem c3191tr_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191tr.values = true := by
  decide +kernel
theorem c3191t_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3191tl c3191tr (by decide +kernel) c3191tl_closed c3191tr_closed
noncomputable def c3191 : VerifiedNonhalting4 := ⟨c3191M,
  GhostNGram.check_neverHalts c3191M c3191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3191t_closed)⟩
noncomputable def c3192M : Machine 4 := unpackMachine4 14101471397
noncomputable def c3192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff0fc800ec0380f10337c3000c0c30f030ccd
noncomputable def c3192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3192t⟩
theorem c3192t_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192t.values = true := by
  decide +kernel
noncomputable def c3192 : VerifiedNonhalting4 := ⟨c3192M,
  GhostNGram.check_neverHalts c3192M c3192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3192t_closed)⟩
noncomputable def c3193M : Machine 4 := unpackMachine4 14104671397
noncomputable def c3193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4c310cc4f31f3c3c0c00c3c30fcc3f0c
noncomputable def c3193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ff0ce30fcf3fc03b30e3f340f20fc80ce
noncomputable def c3193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3193tl c3193tr
noncomputable def c3193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3193t⟩
theorem c3193tl_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193tl.values = true := by
  decide +kernel
theorem c3193tr_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193tr.values = true := by
  decide +kernel
theorem c3193t_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3193tl c3193tr (by decide +kernel) c3193tl_closed c3193tr_closed
noncomputable def c3193 : VerifiedNonhalting4 := ⟨c3193M,
  GhostNGram.check_neverHalts c3193M c3193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3193t_closed)⟩
noncomputable def c3194M : Machine 4 := unpackMachine4 14133471397
noncomputable def c3194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f1f033cccff303f03fc0cf000c3c30f3c3ff0
noncomputable def c3194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffcff8c3f3cfc0fec3f83f20f34fcdc0f83fe
noncomputable def c3194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3194tl c3194tr
noncomputable def c3194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3194t⟩
theorem c3194tl_closed : every (GhostNGram.checkLocal c3194M c3194S 1) c3194tl.values = true := by
  decide +kernel
theorem c3194tr_closed : every (GhostNGram.checkLocal c3194M c3194S 1) c3194tr.values = true := by
  decide +kernel
theorem c3194t_closed : every (GhostNGram.checkLocal c3194M c3194S 1) c3194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3194tl c3194tr (by decide +kernel) c3194tl_closed c3194tr_closed
noncomputable def c3194 : VerifiedNonhalting4 := ⟨c3194M,
  GhostNGram.check_neverHalts c3194M c3194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3194t_closed)⟩
noncomputable def c3195M : Machine 4 := unpackMachine4 14146295397
noncomputable def c3195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc3f203c4ccd000fc0c0c3033000c3c30fcc3f0c
noncomputable def c3195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3195t⟩
theorem c3195t_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195t.values = true := by
  decide +kernel
noncomputable def c3195 : VerifiedNonhalting4 := ⟨c3195M,
  GhostNGram.check_neverHalts c3195M c3195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3195t_closed)⟩
noncomputable def c3196M : Machine 4 := unpackMachine4 14210295397
noncomputable def c3196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc00c430cfc33cccf3c3ff000c3c30fcc3c0c
noncomputable def c3196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff03c83f203c4ccd3f34003
noncomputable def c3196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c3196tl c3196tr
noncomputable def c3196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3196t⟩
theorem c3196tl_closed : every (GhostNGram.checkLocal c3196M c3196S 1) c3196tl.values = true := by
  decide +kernel
theorem c3196tr_closed : every (GhostNGram.checkLocal c3196M c3196S 1) c3196tr.values = true := by
  decide +kernel
theorem c3196t_closed : every (GhostNGram.checkLocal c3196M c3196S 1) c3196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c3196tl c3196tr (by decide +kernel) c3196tl_closed c3196tr_closed
noncomputable def c3196 : VerifiedNonhalting4 := ⟨c3196M,
  GhostNGram.check_neverHalts c3196M c3196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3196t_closed)⟩
noncomputable def c3197M : Machine 4 := unpackMachine4 14338295397
noncomputable def c3197tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fcc0cf0f3c033000c0c30f0c0f30
noncomputable def c3197tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330f0c3033c0c0c33f0c
noncomputable def c3197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c3197tll c3197tlr
noncomputable def c3197trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30fc80030c0c3cd03c40cd3334fcd
noncomputable def c3197trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcf3f00fcc3f0cfc0ff
noncomputable def c3197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c3197trl c3197trr
noncomputable def c3197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3197tl c3197tr
noncomputable def c3197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3197t⟩
theorem c3197tll_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197tll.values = true := by
  decide +kernel
theorem c3197tlr_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197tlr.values = true := by
  decide +kernel
theorem c3197tl_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c3197tll c3197tlr (by decide +kernel) c3197tll_closed c3197tlr_closed
theorem c3197trl_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197trl.values = true := by
  decide +kernel
theorem c3197trr_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197trr.values = true := by
  decide +kernel
theorem c3197tr_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c3197trl c3197trr (by decide +kernel) c3197trl_closed c3197trr_closed
theorem c3197t_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3197tl c3197tr (by decide +kernel) c3197tl_closed c3197tr_closed
noncomputable def c3197 : VerifiedNonhalting4 := ⟨c3197M,
  GhostNGram.check_neverHalts c3197M c3197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3197t_closed)⟩
noncomputable def c3198M : Machine 4 := unpackMachine4 14466295397
noncomputable def c3198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff33343f2000c30cfc33f3000c3c30f0300f1
noncomputable def c3198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3198t⟩
theorem c3198t_closed : every (GhostNGram.checkLocal c3198M c3198S 1) c3198t.values = true := by
  decide +kernel
noncomputable def c3198 : VerifiedNonhalting4 := ⟨c3198M,
  GhostNGram.check_neverHalts c3198M c3198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3198t_closed)⟩
noncomputable def c3199M : Machine 4 := unpackMachine4 14530295397
noncomputable def c3199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3030cfc33cccf3c3ff000c3c30fcc3c0c
noncomputable def c3199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff03c83f203c4ccd3f34003
noncomputable def c3199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c3199tl c3199tr
noncomputable def c3199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3199t⟩
theorem c3199tl_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199tl.values = true := by
  decide +kernel
theorem c3199tr_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199tr.values = true := by
  decide +kernel
theorem c3199t_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c3199tl c3199tr (by decide +kernel) c3199tl_closed c3199tr_closed
noncomputable def c3199 : VerifiedNonhalting4 := ⟨c3199M,
  GhostNGram.check_neverHalts c3199M c3199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3199t_closed)⟩
noncomputable def c3200M : Machine 4 := unpackMachine4 14658295397
noncomputable def c3200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff33343f2000c30cfc33f3000c3c30f0300f1
noncomputable def c3200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3200t⟩
theorem c3200t_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200t.values = true := by
  decide +kernel
noncomputable def c3200 : VerifiedNonhalting4 := ⟨c3200M,
  GhostNGram.check_neverHalts c3200M c3200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3200t_closed)⟩
noncomputable def c3201M : Machine 4 := unpackMachine4 14786295397
noncomputable def c3201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fc03330fcccd03c40cd0fc830cfcc3c0c0cc003030c3c303cc3f0c
noncomputable def c3201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3201t⟩
theorem c3201t_closed : every (GhostNGram.checkLocal c3201M c3201S 1) c3201t.values = true := by
  decide +kernel
noncomputable def c3201 : VerifiedNonhalting4 := ⟨c3201M,
  GhostNGram.check_neverHalts c3201M c3201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3201t_closed)⟩
noncomputable def c3202M : Machine 4 := unpackMachine4 14978295397
noncomputable def c3202tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c3202tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd3337fcc3c33f0cf3300f1
noncomputable def c3202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c3202tll c3202tlr
noncomputable def c3202trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc33ff343f200cfc33
noncomputable def c3202trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c3202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c3202trl c3202trr
noncomputable def c3202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3202tl c3202tr
noncomputable def c3202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3202t⟩
theorem c3202tll_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202tll.values = true := by
  decide +kernel
theorem c3202tlr_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202tlr.values = true := by
  decide +kernel
theorem c3202tl_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c3202tll c3202tlr (by decide +kernel) c3202tll_closed c3202tlr_closed
theorem c3202trl_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202trl.values = true := by
  decide +kernel
theorem c3202trr_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202trr.values = true := by
  decide +kernel
theorem c3202tr_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c3202trl c3202trr (by decide +kernel) c3202trl_closed c3202trr_closed
theorem c3202t_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3202tl c3202tr (by decide +kernel) c3202tl_closed c3202tr_closed
noncomputable def c3202 : VerifiedNonhalting4 := ⟨c3202M,
  GhostNGram.check_neverHalts c3202M c3202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3202t_closed)⟩
noncomputable def c3203M : Machine 4 := unpackMachine4 15106295397
noncomputable def c3203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333c0c0c33f0c03c3cf000c3c30fcc3ff0
noncomputable def c3203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff3f343f203c43f13334033
noncomputable def c3203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3203tl c3203tr
noncomputable def c3203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3203t⟩
theorem c3203tl_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203tl.values = true := by
  decide +kernel
theorem c3203tr_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203tr.values = true := by
  decide +kernel
theorem c3203t_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3203tl c3203tr (by decide +kernel) c3203tl_closed c3203tr_closed
noncomputable def c3203 : VerifiedNonhalting4 := ⟨c3203M,
  GhostNGram.check_neverHalts c3203M c3203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3203t_closed)⟩
noncomputable def c3204M : Machine 4 := unpackMachine4 15170295397
noncomputable def c3204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff33343f200cc30cfc33f3000c3c30f0300f1
noncomputable def c3204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3204t⟩
theorem c3204t_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204t.values = true := by
  decide +kernel
noncomputable def c3204 : VerifiedNonhalting4 := ⟨c3204M,
  GhostNGram.check_neverHalts c3204M c3204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3204t_closed)⟩
noncomputable def c3205M : Machine 4 := unpackMachine4 15234295397
noncomputable def c3205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3030cfc33cccf3c3ff000c3c30fcc3c0c
noncomputable def c3205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc3f23334fcd03c8033
noncomputable def c3205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3205tl c3205tr
noncomputable def c3205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3205t⟩
theorem c3205tl_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205tl.values = true := by
  decide +kernel
theorem c3205tr_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205tr.values = true := by
  decide +kernel
theorem c3205t_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3205tl c3205tr (by decide +kernel) c3205tl_closed c3205tr_closed
noncomputable def c3205 : VerifiedNonhalting4 := ⟨c3205M,
  GhostNGram.check_neverHalts c3205M c3205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3205t_closed)⟩
noncomputable def c3206M : Machine 4 := unpackMachine4 15298295397
noncomputable def c3206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3030cfc33cccf3c3ff000c3c30fcc3c0c
noncomputable def c3206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff00cc0f33334fcd0fc83f3
noncomputable def c3206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3206tl c3206tr
noncomputable def c3206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3206t⟩
theorem c3206tl_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206tl.values = true := by
  decide +kernel
theorem c3206tr_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206tr.values = true := by
  decide +kernel
theorem c3206t_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3206tl c3206tr (by decide +kernel) c3206tl_closed c3206tr_closed
noncomputable def c3206 : VerifiedNonhalting4 := ⟨c3206M,
  GhostNGram.check_neverHalts c3206M c3206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3206t_closed)⟩
noncomputable def c3207M : Machine 4 := unpackMachine4 14082303397
noncomputable def c3207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c3207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc0f20c34ccd3f343f2
noncomputable def c3207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3207tl c3207tr
noncomputable def c3207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3207t⟩
theorem c3207tl_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207tl.values = true := by
  decide +kernel
theorem c3207tr_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207tr.values = true := by
  decide +kernel
theorem c3207t_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3207tl c3207tr (by decide +kernel) c3207tl_closed c3207tr_closed
noncomputable def c3207 : VerifiedNonhalting4 := ⟨c3207M,
  GhostNGram.check_neverHalts c3207M c3207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3207t_closed)⟩
noncomputable def c3208M : Machine 4 := unpackMachine4 14085511397
noncomputable def c3208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccffc3c0cf333cf000c3c3003c03f0
noncomputable def c3208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc3f20fc4ccd3f3430e
noncomputable def c3208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3208tl c3208tr
noncomputable def c3208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3208t⟩
theorem c3208tl_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tl.values = true := by
  decide +kernel
theorem c3208tr_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tr.values = true := by
  decide +kernel
theorem c3208t_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3208tl c3208tr (by decide +kernel) c3208tl_closed c3208tr_closed
noncomputable def c3208 : VerifiedNonhalting4 := ⟨c3208M,
  GhostNGram.check_neverHalts c3208M c3208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3208t_closed)⟩
noncomputable def c3209M : Machine 4 := unpackMachine4 14088711397
noncomputable def c3209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc830e30fc0f100c3c30f030ccd
noncomputable def c3209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3209t⟩
theorem c3209t_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209t.values = true := by
  decide +kernel
noncomputable def c3209 : VerifiedNonhalting4 := ⟨c3209M,
  GhostNGram.check_neverHalts c3209M c3209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3209t_closed)⟩
noncomputable def c3210M : Machine 4 := unpackMachine4 14091911397
noncomputable def c3210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f20c38c3f03c4ccd00c3c30f0300f2
noncomputable def c3210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3210t⟩
theorem c3210t_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210t.values = true := by
  decide +kernel
noncomputable def c3210 : VerifiedNonhalting4 := ⟨c3210M,
  GhostNGram.check_neverHalts c3210M c3210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3210t_closed)⟩
noncomputable def c3211M : Machine 4 := unpackMachine4 14101511397
noncomputable def c3211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fcccd0fc830ef033f0c00c3c30fcc00f1
noncomputable def c3211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3211t⟩
theorem c3211t_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211t.values = true := by
  decide +kernel
noncomputable def c3211 : VerifiedNonhalting4 := ⟨c3211M,
  GhostNGram.check_neverHalts c3211M c3211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3211t_closed)⟩
noncomputable def c3212M : Machine 4 := unpackMachine4 14104711397
noncomputable def c3212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c3212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc3f23334fcd03c830e
noncomputable def c3212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3212tl c3212tr
noncomputable def c3212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3212t⟩
theorem c3212tl_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212tl.values = true := by
  decide +kernel
theorem c3212tr_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212tr.values = true := by
  decide +kernel
theorem c3212t_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3212tl c3212tr (by decide +kernel) c3212tl_closed c3212tr_closed
noncomputable def c3212 : VerifiedNonhalting4 := ⟨c3212M,
  GhostNGram.check_neverHalts c3212M c3212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3212t_closed)⟩
noncomputable def c3213M : Machine 4 := unpackMachine4 14120711397
noncomputable def c3213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fc3f20cf83fe03c4cf100c3c30f030ccd
noncomputable def c3213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3213t⟩
theorem c3213t_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213t.values = true := by
  decide +kernel
noncomputable def c3213 : VerifiedNonhalting4 := ⟨c3213M,
  GhostNGram.check_neverHalts c3213M c3213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3213t_closed)⟩
noncomputable def c3214M : Machine 4 := unpackMachine4 14123911397
noncomputable def c3214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30ffc3f3cf83f20cfbf3e33c8ccdf337c0c00c3c3003c7cf2
noncomputable def c3214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3214t⟩
theorem c3214t_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214t.values = true := by
  decide +kernel
noncomputable def c3214 : VerifiedNonhalting4 := ⟨c3214M,
  GhostNGram.check_neverHalts c3214M c3214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3214t_closed)⟩
noncomputable def c3215M : Machine 4 := unpackMachine4 14133511397
noncomputable def c3215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33ccc03c3cf000c3c30fcc3ff0
noncomputable def c3215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc3f20fc4ccd3f3433e
noncomputable def c3215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3215tl c3215tr
noncomputable def c3215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3215t⟩
theorem c3215tl_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tl.values = true := by
  decide +kernel
theorem c3215tr_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tr.values = true := by
  decide +kernel
theorem c3215t_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3215tl c3215tr (by decide +kernel) c3215tl_closed c3215tr_closed
noncomputable def c3215 : VerifiedNonhalting4 := ⟨c3215M,
  GhostNGram.check_neverHalts c3215M c3215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3215t_closed)⟩
noncomputable def c3216M : Machine 4 := unpackMachine4 14136711397
noncomputable def c3216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fcccd0fc833ef033f0c00c3c30fcc00f1
noncomputable def c3216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3216t⟩
theorem c3216t_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216t.values = true := by
  decide +kernel
noncomputable def c3216 : VerifiedNonhalting4 := ⟨c3216M,
  GhostNGram.check_neverHalts c3216M c3216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3216t_closed)⟩
noncomputable def c3217M : Machine 4 := unpackMachine4 14139911397
noncomputable def c3217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf033f0cf333cf000c3c30fcc3ff0
noncomputable def c3217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc3f23334fcd03c833e
noncomputable def c3217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3217tl c3217tr
noncomputable def c3217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3217t⟩
theorem c3217tl_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217tl.values = true := by
  decide +kernel
theorem c3217tr_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217tr.values = true := by
  decide +kernel
theorem c3217t_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3217tl c3217tr (by decide +kernel) c3217tl_closed c3217tr_closed
noncomputable def c3217 : VerifiedNonhalting4 := ⟨c3217M,
  GhostNGram.check_neverHalts c3217M c3217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3217t_closed)⟩
noncomputable def c3218M : Machine 4 := unpackMachine4 14146319397
noncomputable def c3218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff30ff0ffc3c0c33c3cf000c3c3003c03f0
noncomputable def c3218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc3f0cfcf3f3f343f20fc4ccd0f34303
noncomputable def c3218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3218tl c3218tr
noncomputable def c3218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3218t⟩
theorem c3218tl_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218tl.values = true := by
  decide +kernel
theorem c3218tr_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218tr.values = true := by
  decide +kernel
theorem c3218t_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3218tl c3218tr (by decide +kernel) c3218tl_closed c3218tr_closed
noncomputable def c3218 : VerifiedNonhalting4 := ⟨c3218M,
  GhostNGram.check_neverHalts c3218M c3218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3218t_closed)⟩
noncomputable def c3219M : Machine 4 := unpackMachine4 14274319397
noncomputable def c3219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7c0cf333fccf3c0ff000c3c3033c3ff0
noncomputable def c3219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc33f3cfccff0fc83030f34fcd03c8c3f
noncomputable def c3219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3219tl c3219tr
noncomputable def c3219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3219t⟩
theorem c3219tl_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219tl.values = true := by
  decide +kernel
theorem c3219tr_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219tr.values = true := by
  decide +kernel
theorem c3219t_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3219tl c3219tr (by decide +kernel) c3219tl_closed c3219tr_closed
noncomputable def c3219 : VerifiedNonhalting4 := ⟨c3219M,
  GhostNGram.check_neverHalts c3219M c3219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3219t_closed)⟩
noncomputable def c3220M : Machine 4 := unpackMachine4 14466319397
noncomputable def c3220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33ff0f033f0c33c3cf000c3c30fcc0ff0
noncomputable def c3220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc33f3cfccff0fc830333343cd3f34c3f
noncomputable def c3220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3220tl c3220tr
noncomputable def c3220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3220t⟩
theorem c3220tl_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220tl.values = true := by
  decide +kernel
theorem c3220tr_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220tr.values = true := by
  decide +kernel
theorem c3220t_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3220tl c3220tr (by decide +kernel) c3220tl_closed c3220tr_closed
noncomputable def c3220 : VerifiedNonhalting4 := ⟨c3220M,
  GhostNGram.check_neverHalts c3220M c3220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3220t_closed)⟩
noncomputable def c3221M : Machine 4 := unpackMachine4 14530319397
noncomputable def c3221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff30031f033f0cf333cf03fc3f3000c3c3033c3ff0
noncomputable def c3221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc3f0cfcf3f03c83f233343cd3f34303
noncomputable def c3221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3221tl c3221tr
noncomputable def c3221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3221t⟩
theorem c3221tl_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221tl.values = true := by
  decide +kernel
theorem c3221tr_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221tr.values = true := by
  decide +kernel
theorem c3221t_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3221tl c3221tr (by decide +kernel) c3221tl_closed c3221tr_closed
noncomputable def c3221 : VerifiedNonhalting4 := ⟨c3221M,
  GhostNGram.check_neverHalts c3221M c3221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3221t_closed)⟩
noncomputable def c3222M : Machine 4 := unpackMachine4 14914319397
noncomputable def c3222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd3337fcc03c7ccdf030ff0ffc0cf000c3c30f3c3ccc
noncomputable def c3222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3fcc3ff0fcff233c83f20ccc33f
noncomputable def c3222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3222tl c3222tr
noncomputable def c3222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3222t⟩
theorem c3222tl_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tl.values = true := by
  decide +kernel
theorem c3222tr_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tr.values = true := by
  decide +kernel
theorem c3222t_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3222tl c3222tr (by decide +kernel) c3222tl_closed c3222tr_closed
noncomputable def c3222 : VerifiedNonhalting4 := ⟨c3222M,
  GhostNGram.check_neverHalts c3222M c3222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3222t_closed)⟩
noncomputable def c3223M : Machine 4 := unpackMachine4 15106319397
noncomputable def c3223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccffc3c0cfc30cf0f3c3f3000c3c3003c0ff0
noncomputable def c3223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc3f0cfcf3f3f343f20fc4ccd0f34333
noncomputable def c3223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3223tl c3223tr
noncomputable def c3223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3223t⟩
theorem c3223tl_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tl.values = true := by
  decide +kernel
theorem c3223tr_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tr.values = true := by
  decide +kernel
theorem c3223t_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3223tl c3223tr (by decide +kernel) c3223tl_closed c3223tr_closed
noncomputable def c3223 : VerifiedNonhalting4 := ⟨c3223M,
  GhostNGram.check_neverHalts c3223M c3223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3223t_closed)⟩
noncomputable def c3224M : Machine 4 := unpackMachine4 15170319397
noncomputable def c3224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33ff0f033f0c33c3cf000c3c30fcc0ff0
noncomputable def c3224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc33f3cfccff0fc833333343cd3f34c3f
noncomputable def c3224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3224tl c3224tr
noncomputable def c3224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3224t⟩
theorem c3224tl_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224tl.values = true := by
  decide +kernel
theorem c3224tr_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224tr.values = true := by
  decide +kernel
theorem c3224t_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3224tl c3224tr (by decide +kernel) c3224tl_closed c3224tr_closed
noncomputable def c3224 : VerifiedNonhalting4 := ⟨c3224M,
  GhostNGram.check_neverHalts c3224M c3224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3224t_closed)⟩
noncomputable def c3225M : Machine 4 := unpackMachine4 15234319397
noncomputable def c3225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33ff0f033f0c33c3cf000c3c30fcc0ff0
noncomputable def c3225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc3f0cfcf3f03c83f233343cd3f34333
noncomputable def c3225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3225tl c3225tr
noncomputable def c3225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3225t⟩
theorem c3225tl_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225tl.values = true := by
  decide +kernel
theorem c3225tr_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225tr.values = true := by
  decide +kernel
theorem c3225t_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3225tl c3225tr (by decide +kernel) c3225tl_closed c3225tr_closed
noncomputable def c3225 : VerifiedNonhalting4 := ⟨c3225M,
  GhostNGram.check_neverHalts c3225M c3225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3225t_closed)⟩
noncomputable def c3226M : Machine 4 := unpackMachine4 14111143397
noncomputable def c3226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40f1f0f4cfdf3c3c0c00c3c3033c3c31
noncomputable def c3226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc33f3cfff3ff338c3ffff43f2333bc3f
noncomputable def c3226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3226tl c3226tr
noncomputable def c3226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3226t⟩
theorem c3226tl_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226tl.values = true := by
  decide +kernel
theorem c3226tr_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226tr.values = true := by
  decide +kernel
theorem c3226t_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3226tl c3226tr (by decide +kernel) c3226tl_closed c3226tr_closed
noncomputable def c3226 : VerifiedNonhalting4 := ⟨c3226M,
  GhostNGram.check_neverHalts c3226M c3226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3226t_closed)⟩
noncomputable def c3227M : Machine 4 := unpackMachine4 14133543397
noncomputable def c3227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3f430fd3c3f4f03dfc0c400f1fc0f4f3cc3c03033cc3cfc000303c0c033f0fcfc3f3cc
noncomputable def c3227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ff3fcffff3f03cfff0fe0c0fc3f3f00fc8fffdffff40ffd3cff7f3fd0fff4f0fe
noncomputable def c3227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3227tl c3227tr
noncomputable def c3227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3227t⟩
theorem c3227tl_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227tl.values = true := by
  decide +kernel
theorem c3227tr_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227tr.values = true := by
  decide +kernel
theorem c3227t_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3227tl c3227tr (by decide +kernel) c3227tl_closed c3227tr_closed
noncomputable def c3227 : VerifiedNonhalting4 := ⟨c3227M,
  GhostNGram.check_neverHalts c3227M c3227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3227t_closed)⟩
noncomputable def c3228M : Machine 4 := unpackMachine4 14143143397
noncomputable def c3228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7c3df0c40f133f7c0c3330cf000c3c30f3c3ccc
noncomputable def c3228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3f0ffcc3ff0fccfefff43f2f3f833f
noncomputable def c3228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3228tl c3228tr
noncomputable def c3228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3228t⟩
theorem c3228tl_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tl.values = true := by
  decide +kernel
theorem c3228tr_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tr.values = true := by
  decide +kernel
theorem c3228t_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3228tl c3228tr (by decide +kernel) c3228tl_closed c3228tr_closed
noncomputable def c3228 : VerifiedNonhalting4 := ⟨c3228M,
  GhostNGram.check_neverHalts c3228M c3228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3228t_closed)⟩
noncomputable def c3229M : Machine 4 := unpackMachine4 14088751397
noncomputable def c3229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff03bcf20fc8c3ff3f40f133f7c0c00c3c30c0c4cf2
noncomputable def c3229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3229t⟩
theorem c3229t_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229t.values = true := by
  decide +kernel
noncomputable def c3229 : VerifiedNonhalting4 := ⟨c3229M,
  GhostNGram.check_neverHalts c3229M c3229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3229t_closed)⟩
noncomputable def c3230M : Machine 4 := unpackMachine4 14146375397
noncomputable def c3230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cf3303ccf3c03f000c3c3003c3ff0
noncomputable def c3230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc3f20fc4cfd3ff4303
noncomputable def c3230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3230tl c3230tr
noncomputable def c3230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3230t⟩
theorem c3230tl_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tl.values = true := by
  decide +kernel
theorem c3230tr_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tr.values = true := by
  decide +kernel
theorem c3230t_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3230tl c3230tr (by decide +kernel) c3230tl_closed c3230tr_closed
noncomputable def c3230 : VerifiedNonhalting4 := ⟨c3230M,
  GhostNGram.check_neverHalts c3230M c3230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3230t_closed)⟩
noncomputable def c3231M : Machine 4 := unpackMachine4 14210375397
noncomputable def c3231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3303ccff33ff000c3c30f3c3c0c
noncomputable def c3231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fc30333f4ffd0fc8c3f
noncomputable def c3231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3231tl c3231tr
noncomputable def c3231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3231t⟩
theorem c3231tl_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tl.values = true := by
  decide +kernel
theorem c3231tr_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tr.values = true := by
  decide +kernel
theorem c3231t_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3231tl c3231tr (by decide +kernel) c3231tl_closed c3231tr_closed
noncomputable def c3231 : VerifiedNonhalting4 := ⟨c3231M,
  GhostNGram.check_neverHalts c3231M c3231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3231t_closed)⟩
noncomputable def c3232M : Machine 4 := unpackMachine4 14274375397
noncomputable def c3232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3303ccff33ff000c3c30f3c3c0c
noncomputable def c3232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fc3033ff40f20fc8c3f
noncomputable def c3232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3232tl c3232tr
noncomputable def c3232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3232t⟩
theorem c3232tl_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tl.values = true := by
  decide +kernel
theorem c3232tr_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tr.values = true := by
  decide +kernel
theorem c3232t_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3232tl c3232tr (by decide +kernel) c3232tl_closed c3232tr_closed
noncomputable def c3232 : VerifiedNonhalting4 := ⟨c3232M,
  GhostNGram.check_neverHalts c3232M c3232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3232t_closed)⟩
noncomputable def c3233M : Machine 4 := unpackMachine4 14338375397
noncomputable def c3233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4fccff33cccf030ccc0f33ff00fc0ff033c003030c3c30f3c0c0c
noncomputable def c3233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcf3f30fc33f03fc3c30c0c0c33ff40fd33f43fd0fc803f
noncomputable def c3233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3233tl c3233tr
noncomputable def c3233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3233t⟩
theorem c3233tl_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tl.values = true := by
  decide +kernel
theorem c3233tr_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tr.values = true := by
  decide +kernel
theorem c3233t_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3233tl c3233tr (by decide +kernel) c3233tl_closed c3233tr_closed
noncomputable def c3233 : VerifiedNonhalting4 := ⟨c3233M,
  GhostNGram.check_neverHalts c3233M c3233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3233t_closed)⟩
noncomputable def c3234M : Machine 4 := unpackMachine4 14466375397
noncomputable def c3234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cf000c3c30fcc3ff0
noncomputable def c3234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc3f203c4cfd3ff4303
noncomputable def c3234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3234tl c3234tr
noncomputable def c3234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3234t⟩
theorem c3234tl_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234tl.values = true := by
  decide +kernel
theorem c3234tr_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234tr.values = true := by
  decide +kernel
theorem c3234t_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3234tl c3234tr (by decide +kernel) c3234tl_closed c3234tr_closed
noncomputable def c3234 : VerifiedNonhalting4 := ⟨c3234M,
  GhostNGram.check_neverHalts c3234M c3234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3234t_closed)⟩
noncomputable def c3235M : Machine 4 := unpackMachine4 14530375397
noncomputable def c3235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33f0cf3303ccf3c3ff000c3c30fcc3c0c
noncomputable def c3235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff03c83f203c4cfd3ff4303
noncomputable def c3235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c3235tl c3235tr
noncomputable def c3235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3235t⟩
theorem c3235tl_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235tl.values = true := by
  decide +kernel
theorem c3235tr_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235tr.values = true := by
  decide +kernel
theorem c3235t_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c3235tl c3235tr (by decide +kernel) c3235tl_closed c3235tr_closed
noncomputable def c3235 : VerifiedNonhalting4 := ⟨c3235M,
  GhostNGram.check_neverHalts c3235M c3235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3235t_closed)⟩
noncomputable def c3236M : Machine 4 := unpackMachine4 14658375397
noncomputable def c3236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33f0cf3303ccf3c3ff000c3c30fcc3c0c
noncomputable def c3236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc00333f4ffd0fc8303
noncomputable def c3236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3236tl c3236tr
noncomputable def c3236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3236t⟩
theorem c3236tl_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236tl.values = true := by
  decide +kernel
theorem c3236tr_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236tr.values = true := by
  decide +kernel
theorem c3236t_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3236tl c3236tr (by decide +kernel) c3236tl_closed c3236tr_closed
noncomputable def c3236 : VerifiedNonhalting4 := ⟨c3236M,
  GhostNGram.check_neverHalts c3236M c3236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3236t_closed)⟩
noncomputable def c3237M : Machine 4 := unpackMachine4 14786375397
noncomputable def c3237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccff33ff0f033cccf3c03f000c3c3033c0ff0
noncomputable def c3237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff3ff43f20fc4cfd0ff4333
noncomputable def c3237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3237tl c3237tr
noncomputable def c3237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3237t⟩
theorem c3237tl_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237tl.values = true := by
  decide +kernel
theorem c3237tr_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237tr.values = true := by
  decide +kernel
theorem c3237t_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3237tl c3237tr (by decide +kernel) c3237tl_closed c3237tr_closed
noncomputable def c3237 : VerifiedNonhalting4 := ⟨c3237M,
  GhostNGram.check_neverHalts c3237M c3237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3237t_closed)⟩
noncomputable def c3238M : Machine 4 := unpackMachine4 14914375397
noncomputable def c3238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f43f133f7fcc0f30fcc03c7c0c3fc3ff0f3c0030f0c0cf00fc3ccc
noncomputable def c3238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30fcff20ccccf23ff7ffd0fcbc3f
noncomputable def c3238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3238tl c3238tr
noncomputable def c3238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3238t⟩
theorem c3238tl_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238tl.values = true := by
  decide +kernel
theorem c3238tr_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238tr.values = true := by
  decide +kernel
theorem c3238t_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3238tl c3238tr (by decide +kernel) c3238tl_closed c3238tr_closed
noncomputable def c3238 : VerifiedNonhalting4 := ⟨c3238M,
  GhostNGram.check_neverHalts c3238M c3238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3238t_closed)⟩
noncomputable def c3239M : Machine 4 := unpackMachine4 14978375397
noncomputable def c3239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f43f133f7fcc0f30fcc03c7c0c3fc3ff0f3c0030f0c0cf00fc3ccc
noncomputable def c3239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30fccf33fcc3f23ff7ffd0ccfc3f
noncomputable def c3239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3239tl c3239tr
noncomputable def c3239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3239t⟩
theorem c3239tl_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tl.values = true := by
  decide +kernel
theorem c3239tr_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tr.values = true := by
  decide +kernel
theorem c3239t_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3239tl c3239tr (by decide +kernel) c3239tl_closed c3239tr_closed
noncomputable def c3239 : VerifiedNonhalting4 := ⟨c3239M,
  GhostNGram.check_neverHalts c3239M c3239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3239t_closed)⟩
noncomputable def c3240M : Machine 4 := unpackMachine4 15106375397
noncomputable def c3240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33ccc03c3cf000c3c30fcc3ff0
noncomputable def c3240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff3ff43f203c43f133f4333
noncomputable def c3240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3240tl c3240tr
noncomputable def c3240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3240t⟩
theorem c3240tl_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tl.values = true := by
  decide +kernel
theorem c3240tr_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tr.values = true := by
  decide +kernel
theorem c3240t_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3240tl c3240tr (by decide +kernel) c3240tl_closed c3240tr_closed
noncomputable def c3240 : VerifiedNonhalting4 := ⟨c3240M,
  GhostNGram.check_neverHalts c3240M c3240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3240t_closed)⟩
noncomputable def c3241M : Machine 4 := unpackMachine4 15170375397
noncomputable def c3241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cf000c3c30fcc3ff0
noncomputable def c3241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc3f203c4cfd3ff4333
noncomputable def c3241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3241tl c3241tr
noncomputable def c3241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3241t⟩
theorem c3241tl_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241tl.values = true := by
  decide +kernel
theorem c3241tr_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241tr.values = true := by
  decide +kernel
theorem c3241t_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3241tl c3241tr (by decide +kernel) c3241tl_closed c3241tr_closed
noncomputable def c3241 : VerifiedNonhalting4 := ⟨c3241M,
  GhostNGram.check_neverHalts c3241M c3241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3241t_closed)⟩
noncomputable def c3242M : Machine 4 := unpackMachine4 15234375397
noncomputable def c3242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33f0cf3303ccf3c3ff000c3c30fcc3c0c
noncomputable def c3242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc3f233f4ffd03c8333
noncomputable def c3242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3242tl c3242tr
noncomputable def c3242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3242t⟩
theorem c3242tl_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242tl.values = true := by
  decide +kernel
theorem c3242tr_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242tr.values = true := by
  decide +kernel
theorem c3242t_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3242tl c3242tr (by decide +kernel) c3242tl_closed c3242tr_closed
noncomputable def c3242 : VerifiedNonhalting4 := ⟨c3242M,
  GhostNGram.check_neverHalts c3242M c3242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3242t_closed)⟩
noncomputable def c3243M : Machine 4 := unpackMachine4 15298375397
noncomputable def c3243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33f0cf3303ccf3c3ff000c3c30fcc3c0c
noncomputable def c3243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff0ccc0f333f4ffd0fc83f3
noncomputable def c3243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3243tl c3243tr
noncomputable def c3243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3243t⟩
theorem c3243tl_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243tl.values = true := by
  decide +kernel
theorem c3243tr_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243tr.values = true := by
  decide +kernel
theorem c3243t_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3243tl c3243tr (by decide +kernel) c3243tl_closed c3243tr_closed
noncomputable def c3243 : VerifiedNonhalting4 := ⟨c3243M,
  GhostNGram.check_neverHalts c3243M c3243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3243t_closed)⟩
noncomputable def c3244M : Machine 4 := unpackMachine4 14082383397
noncomputable def c3244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cccff33ff000c3c30f3c3c0c
noncomputable def c3244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fc3f233f43fd3ff4c3f
noncomputable def c3244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3244tl c3244tr
noncomputable def c3244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3244t⟩
theorem c3244tl_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244tl.values = true := by
  decide +kernel
theorem c3244tr_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244tr.values = true := by
  decide +kernel
theorem c3244t_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3244tl c3244tr (by decide +kernel) c3244tl_closed c3244tr_closed
noncomputable def c3244 : VerifiedNonhalting4 := ⟨c3244M,
  GhostNGram.check_neverHalts c3244M c3244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3244t_closed)⟩
noncomputable def c3245M : Machine 4 := unpackMachine4 14101591397
noncomputable def c3245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccffc3c0cfc33f3000c3c300cc3cf0
noncomputable def c3245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc3f203c4cfd3ff43ce
noncomputable def c3245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3245tl c3245tr
noncomputable def c3245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3245t⟩
theorem c3245tl_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245tl.values = true := by
  decide +kernel
theorem c3245tr_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245tr.values = true := by
  decide +kernel
theorem c3245t_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3245tl c3245tr (by decide +kernel) c3245tl_closed c3245tr_closed
noncomputable def c3245 : VerifiedNonhalting4 := ⟨c3245M,
  GhostNGram.check_neverHalts c3245M c3245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3245t_closed)⟩
noncomputable def c3246M : Machine 4 := unpackMachine4 14133591397
noncomputable def c3246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f033cccff303f000c3c30f3c3ff0
noncomputable def c3246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fc3fe33f4ffd0fc8c3f
noncomputable def c3246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3246tl c3246tr
noncomputable def c3246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3246t⟩
theorem c3246tl_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tl.values = true := by
  decide +kernel
theorem c3246tr_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tr.values = true := by
  decide +kernel
theorem c3246t_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3246tl c3246tr (by decide +kernel) c3246tl_closed c3246tr_closed
noncomputable def c3246 : VerifiedNonhalting4 := ⟨c3246M,
  GhostNGram.check_neverHalts c3246M c3246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3246t_closed)⟩
noncomputable def c3247M : Machine 4 := unpackMachine4 14146399397
noncomputable def c3247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30fcc3333c0c0333ccc3fc3cf00fc00f000c3c3033c3ff0
noncomputable def c3247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff3cfcc3f0cfccff0c0cffd0fc8cfd03c43f10ff43c3
noncomputable def c3247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3247tl c3247tr
noncomputable def c3247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3247t⟩
theorem c3247tl_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247tl.values = true := by
  decide +kernel
theorem c3247tr_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247tr.values = true := by
  decide +kernel
theorem c3247t_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3247tl c3247tr (by decide +kernel) c3247tl_closed c3247tr_closed
noncomputable def c3247 : VerifiedNonhalting4 := ⟨c3247M,
  GhostNGram.check_neverHalts c3247M c3247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3247t_closed)⟩
noncomputable def c3248M : Machine 4 := unpackMachine4 14466399397
noncomputable def c3248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccc3f33f0cffc3c0c3330cf0f3c033000c3c30fcc0ff0
noncomputable def c3248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0cfcf3f33fc3f20f0c3fd03c4cfd3ff4c3f
noncomputable def c3248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3248tl c3248tr
noncomputable def c3248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3248t⟩
theorem c3248tl_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248tl.values = true := by
  decide +kernel
theorem c3248tr_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248tr.values = true := by
  decide +kernel
theorem c3248t_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3248tl c3248tr (by decide +kernel) c3248tl_closed c3248tr_closed
noncomputable def c3248 : VerifiedNonhalting4 := ⟨c3248M,
  GhostNGram.check_neverHalts c3248M c3248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3248t_closed)⟩
noncomputable def c3249M : Machine 4 := unpackMachine4 14530399397
noncomputable def c3249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfccff30cccf033f0cf333cf03fc3f3000c3c3033c3ff0
noncomputable def c3249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffcf3f30fc33f33fc0f20fc83fd03c4cfd3ff43c3
noncomputable def c3249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c3249tl c3249tr
noncomputable def c3249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3249t⟩
theorem c3249tl_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249tl.values = true := by
  decide +kernel
theorem c3249tr_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249tr.values = true := by
  decide +kernel
theorem c3249t_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c3249tl c3249tr (by decide +kernel) c3249tl_closed c3249tr_closed
noncomputable def c3249 : VerifiedNonhalting4 := ⟨c3249M,
  GhostNGram.check_neverHalts c3249M c3249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3249t_closed)⟩
noncomputable def c3250M : Machine 4 := unpackMachine4 15106399397
noncomputable def c3250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f33fccf030cccf3303f03fc0cf000c3c30f3c3ff0
noncomputable def c3250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0cfcf3f33fc3f20fcc3fd0fc4cfd3ff4c3f
noncomputable def c3250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3250tl c3250tr
noncomputable def c3250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3250t⟩
theorem c3250tl_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250tl.values = true := by
  decide +kernel
theorem c3250tr_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250tr.values = true := by
  decide +kernel
theorem c3250t_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3250tl c3250tr (by decide +kernel) c3250tl_closed c3250tr_closed
noncomputable def c3250 : VerifiedNonhalting4 := ⟨c3250M,
  GhostNGram.check_neverHalts c3250M c3250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3250t_closed)⟩
noncomputable def c3251M : Machine 4 := unpackMachine4 15170399397
noncomputable def c3251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f13333ccc3f30ff0ffc0cf000c3c30f3c3c0c
noncomputable def c3251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc33f3cfccff0fc83f333f43fd3ff4c3f
noncomputable def c3251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3251tl c3251tr
noncomputable def c3251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3251t⟩
theorem c3251tl_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251tl.values = true := by
  decide +kernel
theorem c3251tr_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251tr.values = true := by
  decide +kernel
theorem c3251t_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3251tl c3251tr (by decide +kernel) c3251tl_closed c3251tr_closed
noncomputable def c3251 : VerifiedNonhalting4 := ⟨c3251M,
  GhostNGram.check_neverHalts c3251M c3251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3251t_closed)⟩
noncomputable def c3252M : Machine 4 := unpackMachine4 15234399397
noncomputable def c3252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff33c0c3333cccf3c0ff000c3c3033c3ff0
noncomputable def c3252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc33f3cfccff0fc83f333f43fd3ff4c3f
noncomputable def c3252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3252tl c3252tr
noncomputable def c3252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3252t⟩
theorem c3252tl_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252tl.values = true := by
  decide +kernel
theorem c3252tr_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252tr.values = true := by
  decide +kernel
theorem c3252t_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3252tl c3252tr (by decide +kernel) c3252tl_closed c3252tr_closed
noncomputable def c3252 : VerifiedNonhalting4 := ⟨c3252M,
  GhostNGram.check_neverHalts c3252M c3252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3252t_closed)⟩
noncomputable def c3253M : Machine 4 := unpackMachine4 14088671437
noncomputable def c3253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c3c4ccdf33403100c3c30f0f00f1
noncomputable def c3253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33ffff20fcb3f23fcb00e
noncomputable def c3253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3253tl c3253tr
noncomputable def c3253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3253t⟩
theorem c3253tl_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253tl.values = true := by
  decide +kernel
theorem c3253tr_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253tr.values = true := by
  decide +kernel
theorem c3253t_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3253tl c3253tr (by decide +kernel) c3253tl_closed c3253tr_closed
noncomputable def c3253 : VerifiedNonhalting4 := ⟨c3253M,
  GhostNGram.check_neverHalts c3253M c3253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3253t_closed)⟩
noncomputable def c3254M : Machine 4 := unpackMachine4 14104671437
noncomputable def c3254tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc4c31f0c4331f3c3c3c00c3c30fcc3f3c
noncomputable def c3254tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37f0d3337ccd0c3730dfcc40f1c3c4f0d
noncomputable def c3254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c3254tll c3254tlr
noncomputable def c3254trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc38ff2ffcb00ef3c83f203cb0f233cb3f2
noncomputable def c3254trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3cfff3f33fcc3fc338ccef33bc3f
noncomputable def c3254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3254trl c3254trr
noncomputable def c3254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3254tl c3254tr
noncomputable def c3254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c3254t⟩
theorem c3254tll_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tll.values = true := by
  decide +kernel
theorem c3254tlr_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tlr.values = true := by
  decide +kernel
theorem c3254tl_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c3254tll c3254tlr (by decide +kernel) c3254tll_closed c3254tlr_closed
theorem c3254trl_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254trl.values = true := by
  decide +kernel
theorem c3254trr_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254trr.values = true := by
  decide +kernel
theorem c3254tr_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3254trl c3254trr (by decide +kernel) c3254trl_closed c3254trr_closed
theorem c3254t_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3254tl c3254tr (by decide +kernel) c3254tl_closed c3254tr_closed
noncomputable def c3254 : VerifiedNonhalting4 := ⟨c3254M,
  GhostNGram.check_neverHalts c3254M c3254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3254t_closed)⟩
noncomputable def c3255M : Machine 4 := unpackMachine4 14082295437
noncomputable def c3255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf0ff0ffc3c3cfcc0cf000c3c300cc3cf0
noncomputable def c3255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcfcdff343f23337ccdf3f3ffc03c43cd
noncomputable def c3255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c3255tl c3255tr
noncomputable def c3255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3255t⟩
theorem c3255tl_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tl.values = true := by
  decide +kernel
theorem c3255tr_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tr.values = true := by
  decide +kernel
theorem c3255t_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c3255tl c3255tr (by decide +kernel) c3255tl_closed c3255tr_closed
noncomputable def c3255 : VerifiedNonhalting4 := ⟨c3255M,
  GhostNGram.check_neverHalts c3255M c3255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3255t_closed)⟩
noncomputable def c3256M : Machine 4 := unpackMachine4 14082303437
noncomputable def c3256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd3034031f3f3ffc03c7ff0f0f3f3000c3c30f3c3f3c
noncomputable def c3256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3f03c83f23cffccd3f37f0d0c34f0d3337fcd
noncomputable def c3256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3256tl c3256tr
noncomputable def c3256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3256t⟩
theorem c3256tl_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256tl.values = true := by
  decide +kernel
theorem c3256tr_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256tr.values = true := by
  decide +kernel
theorem c3256t_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3256tl c3256tr (by decide +kernel) c3256tl_closed c3256tr_closed
noncomputable def c3256 : VerifiedNonhalting4 := ⟨c3256M,
  GhostNGram.check_neverHalts c3256M c3256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3256t_closed)⟩
noncomputable def c3257M : Machine 4 := unpackMachine4 14085511437
noncomputable def c3257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0c3cf0f00fcc3c03f000c3c3003c33f0
noncomputable def c3257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ffcf3f03fccff3ffc
noncomputable def c3257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3257tll c3257tlr
noncomputable def c3257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330e3fcbff20c383f2ffc4ccdf3373f2
noncomputable def c3257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcfcefc383cecf3bfce
noncomputable def c3257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3257trl c3257trr
noncomputable def c3257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3257tl c3257tr
noncomputable def c3257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3257t⟩
theorem c3257tll_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257tll.values = true := by
  decide +kernel
theorem c3257tlr_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257tlr.values = true := by
  decide +kernel
theorem c3257tl_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3257tll c3257tlr (by decide +kernel) c3257tll_closed c3257tlr_closed
theorem c3257trl_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257trl.values = true := by
  decide +kernel
theorem c3257trr_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257trr.values = true := by
  decide +kernel
theorem c3257tr_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3257trl c3257trr (by decide +kernel) c3257trl_closed c3257trr_closed
theorem c3257t_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3257tl c3257tr (by decide +kernel) c3257tl_closed c3257tr_closed
noncomputable def c3257 : VerifiedNonhalting4 := ⟨c3257M,
  GhostNGram.check_neverHalts c3257M c3257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3257t_closed)⟩
noncomputable def c3258M : Machine 4 := unpackMachine4 14088711437
noncomputable def c3258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffc38cff0c38ff2ffc8f0ef3370f13337c3c00c3c3003c43f2
noncomputable def c3258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3258t⟩
theorem c3258t_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258t.values = true := by
  decide +kernel
noncomputable def c3258 : VerifiedNonhalting4 := ⟨c3258M,
  GhostNGram.check_neverHalts c3258M c3258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3258t_closed)⟩
noncomputable def c3259M : Machine 4 := unpackMachine4 14091911437
noncomputable def c3259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbccd03cb0f203c70f100c3c30f0f0ccd
noncomputable def c3259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffc38c3f33ff30e3fcbff20c38f0e
noncomputable def c3259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3259tl c3259tr
noncomputable def c3259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3259t⟩
theorem c3259tl_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259tl.values = true := by
  decide +kernel
theorem c3259tr_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259tr.values = true := by
  decide +kernel
theorem c3259t_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3259tl c3259tr (by decide +kernel) c3259tl_closed c3259tr_closed
noncomputable def c3259 : VerifiedNonhalting4 := ⟨c3259M,
  GhostNGram.check_neverHalts c3259M c3259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3259t_closed)⟩
noncomputable def c3260M : Machine 4 := unpackMachine4 14120711437
noncomputable def c3260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcffefffbf3e0cf8f3e0ffbccdf3c4ccd03c4030f0c3c3c33c43f2
noncomputable def c3260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3260t⟩
theorem c3260t_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260t.values = true := by
  decide +kernel
noncomputable def c3260 : VerifiedNonhalting4 := ⟨c3260M,
  GhostNGram.check_neverHalts c3260M c3260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3260t_closed)⟩
noncomputable def c3261M : Machine 4 := unpackMachine4 14123911437
noncomputable def c3261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff3cf83f20cfbf3e33c8ccdf337c3c00c3c3003c7cf2
noncomputable def c3261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3261t⟩
theorem c3261t_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261t.values = true := by
  decide +kernel
noncomputable def c3261 : VerifiedNonhalting4 := ⟨c3261M,
  GhostNGram.check_neverHalts c3261M c3261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3261t_closed)⟩
noncomputable def c3262M : Machine 4 := unpackMachine4 14133511437
noncomputable def c3262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f3cf0ffc3f3000c3c3003c0c3c
noncomputable def c3262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0cf8f3efcf8fcdff34ccd03c43f1f3343f2
noncomputable def c3262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3262tl c3262tr
noncomputable def c3262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3262t⟩
theorem c3262tl_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tl.values = true := by
  decide +kernel
theorem c3262tr_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tr.values = true := by
  decide +kernel
theorem c3262t_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3262tl c3262tr (by decide +kernel) c3262tl_closed c3262tr_closed
noncomputable def c3262 : VerifiedNonhalting4 := ⟨c3262M,
  GhostNGram.check_neverHalts c3262M c3262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3262t_closed)⟩
noncomputable def c3263M : Machine 4 := unpackMachine4 14139911437
noncomputable def c3263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd3337ffc03c7ccdfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c3263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30fcffefff8f3ff3f80fe33f8f3e0fc833efcf83fe
noncomputable def c3263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3263tl c3263tr
noncomputable def c3263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3263t⟩
theorem c3263tl_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263tl.values = true := by
  decide +kernel
theorem c3263tr_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263tr.values = true := by
  decide +kernel
theorem c3263t_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3263tl c3263tr (by decide +kernel) c3263tl_closed c3263tr_closed
noncomputable def c3263 : VerifiedNonhalting4 := ⟨c3263M,
  GhostNGram.check_neverHalts c3263M c3263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3263t_closed)⟩
noncomputable def c3264M : Machine 4 := unpackMachine4 14146319437
noncomputable def c3264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1ffc3c3cf3f3cf00fc00f000c3c3033c0ff0
noncomputable def c3264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0cfcf3ffcfffcd0fc83cd3337ccd3f34303
noncomputable def c3264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3264tl c3264tr
noncomputable def c3264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3264t⟩
theorem c3264tl_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tl.values = true := by
  decide +kernel
theorem c3264tr_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tr.values = true := by
  decide +kernel
theorem c3264t_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3264tl c3264tr (by decide +kernel) c3264tl_closed c3264tr_closed
noncomputable def c3264 : VerifiedNonhalting4 := ⟨c3264M,
  GhostNGram.check_neverHalts c3264M c3264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3264t_closed)⟩
noncomputable def c3265M : Machine 4 := unpackMachine4 14274319437
noncomputable def c3265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf3f3ffc03c4ff0ffc0cf000c3c30f3c3c3c
noncomputable def c3265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc33f3cfff3f0fc83033f37fcd03c8c3f
noncomputable def c3265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3265tl c3265tr
noncomputable def c3265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3265t⟩
theorem c3265tl_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265tl.values = true := by
  decide +kernel
theorem c3265tr_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265tr.values = true := by
  decide +kernel
theorem c3265t_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3265tl c3265tr (by decide +kernel) c3265tl_closed c3265tr_closed
noncomputable def c3265 : VerifiedNonhalting4 := ⟨c3265M,
  GhostNGram.check_neverHalts c3265M c3265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3265t_closed)⟩
noncomputable def c3266M : Machine 4 := unpackMachine4 14466319437
noncomputable def c3266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f0f3f3cf3f3cf03fc3f3000c3c3033c3ff0
noncomputable def c3266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc33f3cfff3fff343f2f3343cd3f34303
noncomputable def c3266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3266tl c3266tr
noncomputable def c3266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3266t⟩
theorem c3266tl_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266tl.values = true := by
  decide +kernel
theorem c3266tr_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266tr.values = true := by
  decide +kernel
theorem c3266t_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3266tl c3266tr (by decide +kernel) c3266tl_closed c3266tr_closed
noncomputable def c3266 : VerifiedNonhalting4 := ⟨c3266M,
  GhostNGram.check_neverHalts c3266M c3266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3266t_closed)⟩
noncomputable def c3267M : Machine 4 := unpackMachine4 14530319437
noncomputable def c3267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3103c7cfcf0f3f3cfff3cf03fc3f3000c3c3033c3ff0
noncomputable def c3267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcf3f30fc33ffcfc0f20fc8fcdf3343cdff34303
noncomputable def c3267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3267tl c3267tr
noncomputable def c3267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3267t⟩
theorem c3267tl_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267tl.values = true := by
  decide +kernel
theorem c3267tr_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267tr.values = true := by
  decide +kernel
theorem c3267t_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3267tl c3267tr (by decide +kernel) c3267tl_closed c3267tr_closed
noncomputable def c3267 : VerifiedNonhalting4 := ⟨c3267M,
  GhostNGram.check_neverHalts c3267M c3267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3267t_closed)⟩
noncomputable def c3268M : Machine 4 := unpackMachine4 14914319437
noncomputable def c3268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f340f1f3f3ffc3334ff0ffc0cf000c3c30f3c3c3c
noncomputable def c3268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3fc333f0fc3f2ff34cf23fc833f
noncomputable def c3268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3268tl c3268tr
noncomputable def c3268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3268t⟩
theorem c3268tl_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268tl.values = true := by
  decide +kernel
theorem c3268tr_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268tr.values = true := by
  decide +kernel
theorem c3268t_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3268tl c3268tr (by decide +kernel) c3268tl_closed c3268tr_closed
noncomputable def c3268 : VerifiedNonhalting4 := ⟨c3268M,
  GhostNGram.check_neverHalts c3268M c3268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3268t_closed)⟩
noncomputable def c3269M : Machine 4 := unpackMachine4 15106319437
noncomputable def c3269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c7f3cffc3c3cf3f0cf0f3c3f3000c3c3003c0ff0
noncomputable def c3269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0cfcf3ffcfffcd0fc83cd3337ccd3f34333
noncomputable def c3269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3269tl c3269tr
noncomputable def c3269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3269t⟩
theorem c3269tl_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269tl.values = true := by
  decide +kernel
theorem c3269tr_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269tr.values = true := by
  decide +kernel
theorem c3269t_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3269tl c3269tr (by decide +kernel) c3269tl_closed c3269tr_closed
noncomputable def c3269 : VerifiedNonhalting4 := ⟨c3269M,
  GhostNGram.check_neverHalts c3269M c3269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3269t_closed)⟩
noncomputable def c3270M : Machine 4 := unpackMachine4 15170319437
noncomputable def c3270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f0f3f3cf3f3cf03fc3f3000c3c3033c3ff0
noncomputable def c3270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc33f3cfff3fff343f2f3343cd3f34333
noncomputable def c3270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3270tl c3270tr
noncomputable def c3270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3270t⟩
theorem c3270tl_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270tl.values = true := by
  decide +kernel
theorem c3270tr_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270tr.values = true := by
  decide +kernel
theorem c3270t_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3270tl c3270tr (by decide +kernel) c3270tl_closed c3270tr_closed
noncomputable def c3270 : VerifiedNonhalting4 := ⟨c3270M,
  GhostNGram.check_neverHalts c3270M c3270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3270t_closed)⟩
noncomputable def c3271M : Machine 4 := unpackMachine4 15234319437
noncomputable def c3271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf13337cfcf0f3f3cfff3cf03fc3f3000c3c3033c3ff0
noncomputable def c3271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0cfcf3ffcfc3f20ccffcd0f34fcd03c8c3f
noncomputable def c3271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3271tl c3271tr
noncomputable def c3271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3271t⟩
theorem c3271tl_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tl.values = true := by
  decide +kernel
theorem c3271tr_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tr.values = true := by
  decide +kernel
theorem c3271t_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3271tl c3271tr (by decide +kernel) c3271tl_closed c3271tr_closed
noncomputable def c3271 : VerifiedNonhalting4 := ⟨c3271M,
  GhostNGram.check_neverHalts c3271M c3271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3271t_closed)⟩
noncomputable def c3272M : Machine 4 := unpackMachine4 14111143437
noncomputable def c3272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfdf3c3c3c00c3c3033c3c31
noncomputable def c3272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cfcf3ffcfccce3ff7ffd0fcbcce
noncomputable def c3272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3272tl c3272tr
noncomputable def c3272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3272t⟩
theorem c3272tl_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tl.values = true := by
  decide +kernel
theorem c3272tr_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tr.values = true := by
  decide +kernel
theorem c3272t_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3272tl c3272tr (by decide +kernel) c3272tl_closed c3272tr_closed
noncomputable def c3272 : VerifiedNonhalting4 := ⟨c3272M,
  GhostNGram.check_neverHalts c3272M c3272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3272t_closed)⟩
noncomputable def c3273M : Machine 4 := unpackMachine4 14143143437
noncomputable def c3273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c3c30f0f3cfc
noncomputable def c3273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffcfef3f43f233f8cff
noncomputable def c3273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3273tl c3273tr
noncomputable def c3273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3273t⟩
theorem c3273tl_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273tl.values = true := by
  decide +kernel
theorem c3273tr_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273tr.values = true := by
  decide +kernel
theorem c3273t_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3273tl c3273tr (by decide +kernel) c3273tl_closed c3273tr_closed
noncomputable def c3273 : VerifiedNonhalting4 := ⟨c3273M,
  GhostNGram.check_neverHalts c3273M c3273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3273t_closed)⟩
noncomputable def c3274M : Machine 4 := unpackMachine4 14088751437
noncomputable def c3274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc3f233cbcf2f0380f133f7c3c00c3c30c0c7cfd
noncomputable def c3274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3274t⟩
theorem c3274t_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274t.values = true := by
  decide +kernel
noncomputable def c3274 : VerifiedNonhalting4 := ⟨c3274M,
  GhostNGram.check_neverHalts c3274M c3274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3274t_closed)⟩
noncomputable def c3275M : Machine 4 := unpackMachine4 14082375437
noncomputable def c3275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f233fccfdfff00f1f3f7cfc0ff3c3c00c3c3033f0ffc
noncomputable def c3275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3275t⟩
theorem c3275t_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275t.values = true := by
  decide +kernel
noncomputable def c3275 : VerifiedNonhalting4 := ⟨c3275M,
  GhostNGram.check_neverHalts c3275M c3275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3275t_closed)⟩
noncomputable def c3276M : Machine 4 := unpackMachine4 14082383437
noncomputable def c3276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fc8cff3ff7cfd0ff7ffd0fc7ffc03c7c3c00c3c30f3f0cfd
noncomputable def c3276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3276t⟩
theorem c3276t_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276t.values = true := by
  decide +kernel
noncomputable def c3276 : VerifiedNonhalting4 := ⟨c3276M,
  GhostNGram.check_neverHalts c3276M c3276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3276t_closed)⟩
noncomputable def c3277M : Machine 4 := unpackMachine4 14111191437
noncomputable def c3277tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaa6601ad390f57ef3bcb09a6601ad390f57af3bcb03d5e01af2c1337af3bcb04cdfbcef2c0f5480039acaa66000123133480039ac01e2000123000000001803c52000060133480001809a660001231337806bcb0
noncomputable def c3277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7880035a5002fbcef3c00000003281002e01af3c1334e7799ec3d539de67b000baf3bcf04cd235e67b2a99ef3b4e401ebbced39007aaf3b4e49a66bced392a99af3b4e49a67bced390f548d799ec
noncomputable def c3277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883782884) c3277tll c3277tlr
noncomputable def c3277trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4cd2bced939334806b64e3d5201ad9380006f3b38200000194e080002f3b382000e01af9180000d79dddaa679de76f407ae779dbd01ea35e76f6a9980035a59a6635e76f6a998d79dbd9a679de76f40006779ddd
noncomputable def c3277trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3e779aef01eb9db1e9c0038d79aef9a679db1e9ea998d6c7a701ea35b1e9ea99e76c7a700019df2e7c0038003897000035f2e7c003af3be564cd3bced938f54ef3b64e000fbcef95a6998d6c7a7
noncomputable def c3277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053524473422) c3277trl c3277trr
noncomputable def c3277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652544972197) c3277tl c3277tr
noncomputable def c3277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bced79de7791af201ac0018000), (unpackWindows 8 3 5 0x1eb54ce69980f13d5299a40038000), c3277t⟩
theorem c3277tll_closed : every (GhostNGram.checkLocal c3277M c3277S 2) c3277tll.values = true := by
  decide +kernel
theorem c3277tlr_closed : every (GhostNGram.checkLocal c3277M c3277S 2) c3277tlr.values = true := by
  decide +kernel
theorem c3277tl_closed : every (GhostNGram.checkLocal c3277M c3277S 2) c3277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883782884) c3277tll c3277tlr (by decide +kernel) c3277tll_closed c3277tlr_closed
theorem c3277trl_closed : every (GhostNGram.checkLocal c3277M c3277S 2) c3277trl.values = true := by
  decide +kernel
theorem c3277trr_closed : every (GhostNGram.checkLocal c3277M c3277S 2) c3277trr.values = true := by
  decide +kernel
theorem c3277tr_closed : every (GhostNGram.checkLocal c3277M c3277S 2) c3277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053524473422) c3277trl c3277trr (by decide +kernel) c3277trl_closed c3277trr_closed
theorem c3277t_closed : every (GhostNGram.checkLocal c3277M c3277S 2) c3277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652544972197) c3277tl c3277tr (by decide +kernel) c3277tl_closed c3277tr_closed
noncomputable def c3277 : VerifiedNonhalting4 := ⟨c3277M,
  GhostNGram.check_neverHalts c3277M c3277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3277t_closed)⟩
noncomputable def c3278M : Machine 4 := unpackMachine4 14143191437
noncomputable def c3278tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c433fc3cff3f3fcfc0f0f0fc000c3f0303c0f3f0fc
noncomputable def c3278tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff3cffbf3fefc3f403f20cff830ff
noncomputable def c3278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3278tl c3278tr
noncomputable def c3278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3278t⟩
theorem c3278tl_closed : every (GhostNGram.checkLocal c3278M c3278S 2) c3278tl.values = true := by
  decide +kernel
theorem c3278tr_closed : every (GhostNGram.checkLocal c3278M c3278S 2) c3278tr.values = true := by
  decide +kernel
theorem c3278t_closed : every (GhostNGram.checkLocal c3278M c3278S 2) c3278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3278tl c3278tr (by decide +kernel) c3278tl_closed c3278tr_closed
noncomputable def c3278 : VerifiedNonhalting4 := ⟨c3278M,
  GhostNGram.check_neverHalts c3278M c3278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3278t_closed)⟩
noncomputable def c3279M : Machine 4 := unpackMachine4 14082399437
noncomputable def c3279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff3f43f20fffcfc03c7c3c00c3c3033f0cfd
noncomputable def c3279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3279t⟩
theorem c3279t_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279t.values = true := by
  decide +kernel
noncomputable def c3279 : VerifiedNonhalting4 := ⟨c3279M,
  GhostNGram.check_neverHalts c3279M c3279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3279t_closed)⟩
noncomputable def c3280M : Machine 4 := unpackMachine4 14085447457
noncomputable def c3280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0c40f1c3c7c3c00c003cc0f0c31
noncomputable def c3280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcce33ff0ce3fcbff20338cce
noncomputable def c3280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3280tl c3280tr
noncomputable def c3280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3280t⟩
theorem c3280tl_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tl.values = true := by
  decide +kernel
theorem c3280tr_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tr.values = true := by
  decide +kernel
theorem c3280t_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3280tl c3280tr (by decide +kernel) c3280tl_closed c3280tr_closed
noncomputable def c3280 : VerifiedNonhalting4 := ⟨c3280M,
  GhostNGram.check_neverHalts c3280M c3280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3280t_closed)⟩
noncomputable def c3281M : Machine 4 := unpackMachine4 14155847457
noncomputable def c3281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f2f3c4032cfc80f1c3c7c3c00c3030f0c4cf1
noncomputable def c3281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3f3bfce300fcce0f3b0cec0380ce333b3ce
noncomputable def c3281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3281tl c3281tr
noncomputable def c3281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3281t⟩
theorem c3281tl_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281tl.values = true := by
  decide +kernel
theorem c3281tr_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281tr.values = true := by
  decide +kernel
theorem c3281t_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3281tl c3281tr (by decide +kernel) c3281tl_closed c3281tr_closed
noncomputable def c3281 : VerifiedNonhalting4 := ⟨c3281M,
  GhostNGram.check_neverHalts c3281M c3281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3281t_closed)⟩
noncomputable def c3282M : Machine 4 := unpackMachine4 14283847457
noncomputable def c3282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8032c0c80f100c3c3cf0c70f1
noncomputable def c3282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333fccce3fcbff2c03bcce
noncomputable def c3282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3282tl c3282tr
noncomputable def c3282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3282t⟩
theorem c3282tl_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tl.values = true := by
  decide +kernel
theorem c3282tr_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tr.values = true := by
  decide +kernel
theorem c3282t_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3282tl c3282tr (by decide +kernel) c3282tl_closed c3282tr_closed
noncomputable def c3282 : VerifiedNonhalting4 := ⟨c3282M,
  GhostNGram.check_neverHalts c3282M c3282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3282t_closed)⟩
noncomputable def c3283M : Machine 4 := unpackMachine4 14347847457
noncomputable def c3283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff200c83f2cfc80f100c3c3cf0c70f1
noncomputable def c3283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333fc003c038ccef33b003
noncomputable def c3283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3283tl c3283tr
noncomputable def c3283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3283t⟩
theorem c3283tl_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tl.values = true := by
  decide +kernel
theorem c3283tr_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tr.values = true := by
  decide +kernel
theorem c3283t_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3283tl c3283tr (by decide +kernel) c3283tl_closed c3283tr_closed
noncomputable def c3283 : VerifiedNonhalting4 := ⟨c3283M,
  GhostNGram.check_neverHalts c3283M c3283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3283t_closed)⟩
noncomputable def c3284M : Machine 4 := unpackMachine4 14475847457
noncomputable def c3284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80f1c3c4032f0f0c3100c003cc0f3c31
noncomputable def c3284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcce300ccff033b0ceffc800ec038cce
noncomputable def c3284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3284tl c3284tr
noncomputable def c3284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3284t⟩
theorem c3284tl_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284tl.values = true := by
  decide +kernel
theorem c3284tr_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284tr.values = true := by
  decide +kernel
theorem c3284t_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3284tl c3284tr (by decide +kernel) c3284tl_closed c3284tr_closed
noncomputable def c3284 : VerifiedNonhalting4 := ⟨c3284M,
  GhostNGram.check_neverHalts c3284M c3284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3284t_closed)⟩
noncomputable def c3285M : Machine 4 := unpackMachine4 14603847457
noncomputable def c3285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc80320fc80f100c3c3cf0c70f1
noncomputable def c3285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333fccceffc800ec03bcce
noncomputable def c3285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3285tl c3285tr
noncomputable def c3285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3285t⟩
theorem c3285tl_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285tl.values = true := by
  decide +kernel
theorem c3285tr_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285tr.values = true := by
  decide +kernel
theorem c3285t_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3285tl c3285tr (by decide +kernel) c3285tl_closed c3285tr_closed
noncomputable def c3285 : VerifiedNonhalting4 := ⟨c3285M,
  GhostNGram.check_neverHalts c3285M c3285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3285t_closed)⟩
noncomputable def c3286M : Machine 4 := unpackMachine4 14859847457
noncomputable def c3286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333fccceffcb00ef33b3f200c83f203c4030f0f3c31c3c4ff2
noncomputable def c3286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3286t⟩
theorem c3286t_closed : every (GhostNGram.checkLocal c3286M c3286S 1) c3286t.values = true := by
  decide +kernel
noncomputable def c3286 : VerifiedNonhalting4 := ⟨c3286M,
  GhostNGram.check_neverHalts c3286M c3286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3286t_closed)⟩
noncomputable def c3287M : Machine 4 := unpackMachine4 14923847457
noncomputable def c3287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f200cbc320fc80f100c3c3cf0c70f1
noncomputable def c3287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffcceffcb00e3338c33
noncomputable def c3287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3287tl c3287tr
noncomputable def c3287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3287t⟩
theorem c3287tl_closed : every (GhostNGram.checkLocal c3287M c3287S 1) c3287tl.values = true := by
  decide +kernel
theorem c3287tr_closed : every (GhostNGram.checkLocal c3287M c3287S 1) c3287tr.values = true := by
  decide +kernel
theorem c3287t_closed : every (GhostNGram.checkLocal c3287M c3287S 1) c3287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3287tl c3287tr (by decide +kernel) c3287tl_closed c3287tr_closed
noncomputable def c3287 : VerifiedNonhalting4 := ⟨c3287M,
  GhostNGram.check_neverHalts c3287M c3287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3287t_closed)⟩
noncomputable def c3288M : Machine 4 := unpackMachine4 14987847457
noncomputable def c3288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc80320fc80f100c3c3cf0c70f1
noncomputable def c3288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffcceffcb00e3338c33
noncomputable def c3288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3288tl c3288tr
noncomputable def c3288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3288t⟩
theorem c3288tl_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288tl.values = true := by
  decide +kernel
theorem c3288tr_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288tr.values = true := by
  decide +kernel
theorem c3288t_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3288tl c3288tr (by decide +kernel) c3288tl_closed c3288tr_closed
noncomputable def c3288 : VerifiedNonhalting4 := ⟨c3288M,
  GhostNGram.check_neverHalts c3288M c3288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3288t_closed)⟩
noncomputable def c3289M : Machine 4 := unpackMachine4 15243847457
noncomputable def c3289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff200c83f2cfc80f100c3c3cf0c70f1
noncomputable def c3289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff338c3333ff0ce003b00e0338cce
noncomputable def c3289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3289tl c3289tr
noncomputable def c3289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3289t⟩
theorem c3289tl_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289tl.values = true := by
  decide +kernel
theorem c3289tr_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289tr.values = true := by
  decide +kernel
theorem c3289t_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3289tl c3289tr (by decide +kernel) c3289tl_closed c3289tr_closed
noncomputable def c3289 : VerifiedNonhalting4 := ⟨c3289M,
  GhostNGram.check_neverHalts c3289M c3289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3289t_closed)⟩
noncomputable def c3290M : Machine 4 := unpackMachine4 15307847457
noncomputable def c3290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3c40320fcbc3100c0c3cf0f00f1
noncomputable def c3290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33ffcceffcb00e3338c33
noncomputable def c3290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3290tl c3290tr
noncomputable def c3290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3290t⟩
theorem c3290tl_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290tl.values = true := by
  decide +kernel
theorem c3290tr_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290tr.values = true := by
  decide +kernel
theorem c3290t_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3290tl c3290tr (by decide +kernel) c3290tl_closed c3290tr_closed
noncomputable def c3290 : VerifiedNonhalting4 := ⟨c3290M,
  GhostNGram.check_neverHalts c3290M c3290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3290t_closed)⟩
noncomputable def c3291M : Machine 4 := unpackMachine4 14095079457
noncomputable def c3291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c40cdc337c3100c0c30f0f00f1
noncomputable def c3291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff03f33ffcce3fcbff2333803f
noncomputable def c3291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3291tl c3291tr
noncomputable def c3291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3291t⟩
theorem c3291tl_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291tl.values = true := by
  decide +kernel
theorem c3291tr_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291tr.values = true := by
  decide +kernel
theorem c3291t_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3291tl c3291tr (by decide +kernel) c3291tl_closed c3291tr_closed
noncomputable def c3291 : VerifiedNonhalting4 := ⟨c3291M,
  GhostNGram.check_neverHalts c3291M c3291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3291t_closed)⟩
noncomputable def c3292M : Machine 4 := unpackMachine4 14095159457
noncomputable def c3292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fdf0f3c3100c0c30f0c00f1
noncomputable def c3292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff333bccecfc8ff2ffcb03f
noncomputable def c3292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3292tl c3292tr
noncomputable def c3292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3292t⟩
theorem c3292tl_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292tl.values = true := by
  decide +kernel
theorem c3292tr_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292tr.values = true := by
  decide +kernel
theorem c3292t_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3292tl c3292tr (by decide +kernel) c3292tl_closed c3292tr_closed
noncomputable def c3292 : VerifiedNonhalting4 := ⟨c3292M,
  GhostNGram.check_neverHalts c3292M c3292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3292t_closed)⟩
noncomputable def c3293M : Machine 4 := unpackMachine4 14101447457
noncomputable def c3293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf10cfc4f0f1fc0c400f1033c40f3c0fcf0f03c000c00f300ccf0ff3c
noncomputable def c3293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc3cff03f383fce3ff3803f23c338fff1fcfc43ff1fffc433ce
noncomputable def c3293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c3293tl c3293tr
noncomputable def c3293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3293t⟩
theorem c3293tl_closed : every (GhostNGram.checkLocal c3293M c3293S 2) c3293tl.values = true := by
  decide +kernel
theorem c3293tr_closed : every (GhostNGram.checkLocal c3293M c3293S 2) c3293tr.values = true := by
  decide +kernel
theorem c3293t_closed : every (GhostNGram.checkLocal c3293M c3293S 2) c3293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c3293tl c3293tr (by decide +kernel) c3293tl_closed c3293tr_closed
noncomputable def c3293 : VerifiedNonhalting4 := ⟨c3293M,
  GhostNGram.check_neverHalts c3293M c3293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3293t_closed)⟩
noncomputable def c3294M : Machine 4 := unpackMachine4 14104671457
noncomputable def c3294tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc43031cc0c7f0313f3c0f03c000c0f0303c3c0f33c
noncomputable def c3294tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3343f0dcfc3430cdff3c4330dcccc400f1fc3c7330d
noncomputable def c3294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c3294tll c3294tlr
noncomputable def c3294trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c338c00e00338c0ce333c803f2ccf34c0f2033c8c3f2
noncomputable def c3294trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cff0c3ff30ff0f3fc333f33338f3cecc0ff333f
noncomputable def c3294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c3294trl c3294trr
noncomputable def c3294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c3294tl c3294tr
noncomputable def c3294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 5 3 2 0xfcc3300), c3294t⟩
theorem c3294tll_closed : every (GhostNGram.checkLocal c3294M c3294S 2) c3294tll.values = true := by
  decide +kernel
theorem c3294tlr_closed : every (GhostNGram.checkLocal c3294M c3294S 2) c3294tlr.values = true := by
  decide +kernel
theorem c3294tl_closed : every (GhostNGram.checkLocal c3294M c3294S 2) c3294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c3294tll c3294tlr (by decide +kernel) c3294tll_closed c3294tlr_closed
theorem c3294trl_closed : every (GhostNGram.checkLocal c3294M c3294S 2) c3294trl.values = true := by
  decide +kernel
theorem c3294trr_closed : every (GhostNGram.checkLocal c3294M c3294S 2) c3294trr.values = true := by
  decide +kernel
theorem c3294tr_closed : every (GhostNGram.checkLocal c3294M c3294S 2) c3294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c3294trl c3294trr (by decide +kernel) c3294trl_closed c3294trr_closed
theorem c3294t_closed : every (GhostNGram.checkLocal c3294M c3294S 2) c3294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c3294tl c3294tr (by decide +kernel) c3294tl_closed c3294tr_closed
noncomputable def c3294 : VerifiedNonhalting4 := ⟨c3294M,
  GhostNGram.check_neverHalts c3294M c3294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3294t_closed)⟩
noncomputable def c3295M : Machine 4 := unpackMachine4 14104711457
noncomputable def c3295tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3c3c0f0fc3c3ccf0f330000c0f0303f0c0ff30
noncomputable def c3295tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c400f1fc3c7f331fc0c40c31ff0c7ff31
noncomputable def c3295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c3295tll c3295tlr
noncomputable def c3295trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303800f200fc830cdfffc4330d0fc343ccd
noncomputable def c3295trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc3c3f0c3fcffce3c338fcce3cf38303f
noncomputable def c3295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c3295trl c3295trr
noncomputable def c3295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c3295tl c3295tr
noncomputable def c3295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3295t⟩
theorem c3295tll_closed : every (GhostNGram.checkLocal c3295M c3295S 2) c3295tll.values = true := by
  decide +kernel
theorem c3295tlr_closed : every (GhostNGram.checkLocal c3295M c3295S 2) c3295tlr.values = true := by
  decide +kernel
theorem c3295tl_closed : every (GhostNGram.checkLocal c3295M c3295S 2) c3295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c3295tll c3295tlr (by decide +kernel) c3295tll_closed c3295tlr_closed
theorem c3295trl_closed : every (GhostNGram.checkLocal c3295M c3295S 2) c3295trl.values = true := by
  decide +kernel
theorem c3295trr_closed : every (GhostNGram.checkLocal c3295M c3295S 2) c3295trr.values = true := by
  decide +kernel
theorem c3295tr_closed : every (GhostNGram.checkLocal c3295M c3295S 2) c3295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c3295trl c3295trr (by decide +kernel) c3295trl_closed c3295trr_closed
theorem c3295t_closed : every (GhostNGram.checkLocal c3295M c3295S 2) c3295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c3295tl c3295tr (by decide +kernel) c3295tl_closed c3295tr_closed
noncomputable def c3295 : VerifiedNonhalting4 := ⟨c3295M,
  GhostNGram.check_neverHalts c3295M c3295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3295t_closed)⟩
noncomputable def c3296M : Machine 4 := unpackMachine4 14299847457
noncomputable def c3296tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb56c0001c5ab9b000038200000194e0800033523820000000ca05074000038200000000600078800058c3c560000a06c740000382
noncomputable def c3296tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe566ad2c00380038973daa0016cced5c8000b3b01ec02b2ba8e83800040301e200158b800380acd463daa003b36b3638000403
noncomputable def c3296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22653214) c3296tl c3296tr
noncomputable def c3296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x159a015800140018000), (unpackWindows 11 3 5 0x16ae6b9b00f63daa03c6c7420e8cd8e741c0038000), c3296t⟩
theorem c3296tl_closed : every (GhostNGram.checkLocal c3296M c3296S 2) c3296tl.values = true := by
  decide +kernel
theorem c3296tr_closed : every (GhostNGram.checkLocal c3296M c3296S 2) c3296tr.values = true := by
  decide +kernel
theorem c3296t_closed : every (GhostNGram.checkLocal c3296M c3296S 2) c3296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22653214) c3296tl c3296tr (by decide +kernel) c3296tl_closed c3296tr_closed
noncomputable def c3296 : VerifiedNonhalting4 := ⟨c3296M,
  GhostNGram.check_neverHalts c3296M c3296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3296t_closed)⟩
noncomputable def c3297M : Machine 4 := unpackMachine4 14491847457
noncomputable def c3297tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0310f0c40f3c3fcf030313f0f0033c000c0003c3c0f0f33c
noncomputable def c3297tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc7fcf10cfc7f3f10c3c7f0f1fccc7ff31003c43cf1
noncomputable def c3297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261169) c3297tll c3297tlr
noncomputable def c3297trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcce00f383f0e00338f0ce00fc80c0e000c8033203cc8330e
noncomputable def c3297trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc33c30ff0c30ff0f00c30c303f38ffce0c00c3cc3
noncomputable def c3297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c3297trl c3297trr
noncomputable def c3297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3297tl c3297tr
noncomputable def c3297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3297t⟩
theorem c3297tll_closed : every (GhostNGram.checkLocal c3297M c3297S 2) c3297tll.values = true := by
  decide +kernel
theorem c3297tlr_closed : every (GhostNGram.checkLocal c3297M c3297S 2) c3297tlr.values = true := by
  decide +kernel
theorem c3297tl_closed : every (GhostNGram.checkLocal c3297M c3297S 2) c3297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261169) c3297tll c3297tlr (by decide +kernel) c3297tll_closed c3297tlr_closed
theorem c3297trl_closed : every (GhostNGram.checkLocal c3297M c3297S 2) c3297trl.values = true := by
  decide +kernel
theorem c3297trr_closed : every (GhostNGram.checkLocal c3297M c3297S 2) c3297trr.values = true := by
  decide +kernel
theorem c3297tr_closed : every (GhostNGram.checkLocal c3297M c3297S 2) c3297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c3297trl c3297trr (by decide +kernel) c3297trl_closed c3297trr_closed
theorem c3297t_closed : every (GhostNGram.checkLocal c3297M c3297S 2) c3297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3297tl c3297tr (by decide +kernel) c3297tl_closed c3297tr_closed
noncomputable def c3297 : VerifiedNonhalting4 := ⟨c3297M,
  GhostNGram.check_neverHalts c3297M c3297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3297t_closed)⟩
noncomputable def c3298M : Machine 4 := unpackMachine4 14619847457
noncomputable def c3298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc7fff1fc3c7ff31003c7fcf1ff0c4ff3cfc0c4fc3c000c0f03c3ccf3f331
noncomputable def c3298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff0f3fc30033cf38ffce0f00c3f0e3c3380c0e00fc8000e0cc38fcce
noncomputable def c3298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c3298tl c3298tr
noncomputable def c3298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3298t⟩
theorem c3298tl_closed : every (GhostNGram.checkLocal c3298M c3298S 2) c3298tl.values = true := by
  decide +kernel
theorem c3298tr_closed : every (GhostNGram.checkLocal c3298M c3298S 2) c3298tr.values = true := by
  decide +kernel
theorem c3298t_closed : every (GhostNGram.checkLocal c3298M c3298S 2) c3298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c3298tl c3298tr (by decide +kernel) c3298tl_closed c3298tr_closed
noncomputable def c3298 : VerifiedNonhalting4 := ⟨c3298M,
  GhostNGram.check_neverHalts c3298M c3298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3298t_closed)⟩
noncomputable def c3299M : Machine 4 := unpackMachine4 14875847457
noncomputable def c3299tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf331fccc7f0313f0c7fc313ccf0ff3c000c0f03c3f0f0f031
noncomputable def c3299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc4f3f1fcfc4fff1fc3c4fcf1ffcc400f13c3c7fcf1
noncomputable def c3299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c3299tll c3299tlr
noncomputable def c3299trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3383f0e0c338f0ce00c38330e030c803f2030380f0e
noncomputable def c3299trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc33330fccc30ff3ff3830330cf38f3ce0ff383c33
noncomputable def c3299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c3299trl c3299trr
noncomputable def c3299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c3299tl c3299tr
noncomputable def c3299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3299t⟩
theorem c3299tll_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299tll.values = true := by
  decide +kernel
theorem c3299tlr_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299tlr.values = true := by
  decide +kernel
theorem c3299tl_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c3299tll c3299tlr (by decide +kernel) c3299tll_closed c3299tlr_closed
theorem c3299trl_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299trl.values = true := by
  decide +kernel
theorem c3299trr_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299trr.values = true := by
  decide +kernel
theorem c3299tr_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c3299trl c3299trr (by decide +kernel) c3299trl_closed c3299trr_closed
theorem c3299t_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c3299tl c3299tr (by decide +kernel) c3299tl_closed c3299tr_closed
noncomputable def c3299 : VerifiedNonhalting4 := ⟨c3299M,
  GhostNGram.check_neverHalts c3299M c3299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3299t_closed)⟩
noncomputable def c3300M : Machine 4 := unpackMachine4 14939847457
noncomputable def c3300tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3352382bd6e0001c5af5b800038200000194e080004b123820000000ca05274800038200000000600078800058c3c560000a06e748000382
noncomputable def c3300tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeec4b17af5be2589563dea003b17ab7a800ec5e01ee076255af5b81d89560000566a478078800562e000e02b351807be258956
noncomputable def c3300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103123230) c3300tll c3300tlr
noncomputable def c3300trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ee02b2baaf5bbb12ae201ef2c4ab8af5bcb12ae2adeb2c4b17af5b800eae2adeaec4b178003cb12c5e3deb2c4b17807bbb12ae2
noncomputable def c3300trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe566af2c003e258bcb3deb8962f2eb7ae258bcbadea0002eecf7a81d8bcbadce000120c00380038973dea0016eceb7a81d8bcb
noncomputable def c3300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1001666905219) c3300trl c3300trr
noncomputable def c3300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063737437278) c3300tl c3300tr
noncomputable def c3300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xacd625803b12c49d89000e015800140018000), (unpackWindows 11 3 5 0x17adc07bd6f53dea03c6e74a4e9adce749c0038000), c3300t⟩
theorem c3300tll_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300tll.values = true := by
  decide +kernel
theorem c3300tlr_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300tlr.values = true := by
  decide +kernel
theorem c3300tl_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103123230) c3300tll c3300tlr (by decide +kernel) c3300tll_closed c3300tlr_closed
theorem c3300trl_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300trl.values = true := by
  decide +kernel
theorem c3300trr_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300trr.values = true := by
  decide +kernel
theorem c3300tr_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1001666905219) c3300trl c3300trr (by decide +kernel) c3300trl_closed c3300trr_closed
theorem c3300t_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063737437278) c3300tl c3300tr (by decide +kernel) c3300tl_closed c3300tr_closed
noncomputable def c3300 : VerifiedNonhalting4 := ⟨c3300M,
  GhostNGram.check_neverHalts c3300M c3300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3300t_closed)⟩
noncomputable def c3301M : Machine 4 := unpackMachine4 15259847457
noncomputable def c3301tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff31fc0c7fc31fccc4f33c000c0f03c3f0f0ff3c
noncomputable def c3301tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc8033203ccbfff1fc3c7fcf1fcfc40032
noncomputable def c3301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3301tll c3301tlr
noncomputable def c3301trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3803ce3cf38f0ce0cc383f0e00338fcce
noncomputable def c3301trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc3ff30c3fc3cf30c0cc3c330c3cc33f3
noncomputable def c3301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c3301trl c3301trr
noncomputable def c3301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c3301tl c3301tr
noncomputable def c3301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3301t⟩
theorem c3301tll_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301tll.values = true := by
  decide +kernel
theorem c3301tlr_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301tlr.values = true := by
  decide +kernel
theorem c3301tl_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3301tll c3301tlr (by decide +kernel) c3301tll_closed c3301tlr_closed
theorem c3301trl_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301trl.values = true := by
  decide +kernel
theorem c3301trr_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301trr.values = true := by
  decide +kernel
theorem c3301tr_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c3301trl c3301trr (by decide +kernel) c3301trl_closed c3301trr_closed
theorem c3301t_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c3301tl c3301tr (by decide +kernel) c3301tl_closed c3301tr_closed
noncomputable def c3301 : VerifiedNonhalting4 := ⟨c3301M,
  GhostNGram.check_neverHalts c3301M c3301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3301t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
