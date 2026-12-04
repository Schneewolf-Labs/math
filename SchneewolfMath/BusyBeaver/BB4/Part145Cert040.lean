import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c3157M : Machine 4 := unpackMachine4 1205452477
noncomputable def c3157tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c3157tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff333cc3f33ccc03330cc33303cc
noncomputable def c3157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c3157tll c3157tlr
noncomputable def c3157trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf34ff1c3c43f1cfc7ff1
noncomputable def c3157trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3fecff80fec0c803ec0fb0fe
noncomputable def c3157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3157trl c3157trr
noncomputable def c3157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3157tl c3157tr
noncomputable def c3157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3157t⟩
theorem c3157tll_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157tll.values = true := by
  decide +kernel
theorem c3157tlr_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157tlr.values = true := by
  decide +kernel
theorem c3157tl_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c3157tll c3157tlr (by decide +kernel) c3157tll_closed c3157tlr_closed
theorem c3157trl_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157trl.values = true := by
  decide +kernel
theorem c3157trr_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157trr.values = true := by
  decide +kernel
theorem c3157tr_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3157trl c3157trr (by decide +kernel) c3157trl_closed c3157trr_closed
theorem c3157t_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3157tl c3157tr (by decide +kernel) c3157tl_closed c3157tr_closed
noncomputable def c3157 : VerifiedNonhalting4 := ⟨c3157M,
  GhostNGram.check_neverHalts c3157M c3157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3157t_closed)⟩
noncomputable def c3158M : Machine 4 := unpackMachine4 1205460477
noncomputable def c3158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c403103c4fcc3333cccff33ff0cfc0ff0f3c003030c0cf00fc0c0c
noncomputable def c3158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0fecffb03eff3703203fb3cdc3343cd00373f13fc7ff10334fcd
noncomputable def c3158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3158tl c3158tr
noncomputable def c3158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3158t⟩
theorem c3158tl_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158tl.values = true := by
  decide +kernel
theorem c3158tr_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158tr.values = true := by
  decide +kernel
theorem c3158t_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3158tl c3158tr (by decide +kernel) c3158tl_closed c3158tr_closed
noncomputable def c3158 : VerifiedNonhalting4 := ⟨c3158M,
  GhostNGram.check_neverHalts c3158M c3158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3158t_closed)⟩
noncomputable def c3159M : Machine 4 := unpackMachine4 1205468477
noncomputable def c3159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13f30cccf333fccffc33f03fc3cf000c0cf00fc0c0c
noncomputable def c3159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c3fb03e03f83feff373cd3f37ff1cfc4ff10f37032
noncomputable def c3159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3159tl c3159tr
noncomputable def c3159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3159t⟩
theorem c3159tl_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159tl.values = true := by
  decide +kernel
theorem c3159tr_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159tr.values = true := by
  decide +kernel
theorem c3159t_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3159tl c3159tr (by decide +kernel) c3159tl_closed c3159tr_closed
noncomputable def c3159 : VerifiedNonhalting4 := ⟨c3159M,
  GhostNGram.check_neverHalts c3159M c3159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3159t_closed)⟩
noncomputable def c3160M : Machine 4 := unpackMachine4 1205500477
noncomputable def c3160t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cc0fcd300c8c0fe0c0300f31000c033f00ffc000f1
noncomputable def c3160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3160t⟩
theorem c3160t_closed : every (GhostNGram.checkLocal c3160M c3160S 2) c3160t.values = true := by
  decide +kernel
noncomputable def c3160 : VerifiedNonhalting4 := ⟨c3160M,
  GhostNGram.check_neverHalts c3160M c3160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3160t_closed)⟩
noncomputable def c3161M : Machine 4 := unpackMachine4 1205508477
noncomputable def c3161tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff10cf303fcc003c43ff0000c033f003fc0300c
noncomputable def c3161tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff333ffb30330cfccc3fe300c80f32303f80ffe
noncomputable def c3161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c3161tl c3161tr
noncomputable def c3161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3161t⟩
theorem c3161tl_closed : every (GhostNGram.checkLocal c3161M c3161S 2) c3161tl.values = true := by
  decide +kernel
theorem c3161tr_closed : every (GhostNGram.checkLocal c3161M c3161S 2) c3161tr.values = true := by
  decide +kernel
theorem c3161t_closed : every (GhostNGram.checkLocal c3161M c3161S 2) c3161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c3161tl c3161tr (by decide +kernel) c3161tl_closed c3161tr_closed
noncomputable def c3161 : VerifiedNonhalting4 := ⟨c3161M,
  GhostNGram.check_neverHalts c3161M c3161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3161t_closed)⟩
noncomputable def c3162M : Machine 4 := unpackMachine4 1205532477
noncomputable def c3162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13f30cccf333fccffc33f03fc3cf000c0cf00fc0c0c
noncomputable def c3162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cc0fec0cb03ec3fb3fd3ff7ff1cfc4ff10ff7ffd
noncomputable def c3162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3162tl c3162tr
noncomputable def c3162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3162t⟩
theorem c3162tl_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tl.values = true := by
  decide +kernel
theorem c3162tr_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tr.values = true := by
  decide +kernel
theorem c3162t_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3162tl c3162tr (by decide +kernel) c3162tl_closed c3162tr_closed
noncomputable def c3162 : VerifiedNonhalting4 := ⟨c3162M,
  GhostNGram.check_neverHalts c3162M c3162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3162t_closed)⟩
noncomputable def c3163M : Machine 4 := unpackMachine4 1205540477
noncomputable def c3163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c7c3103c4fcc3333cccff33ff0cfc0ff0f3c0030f0c0cf00fc0c0c
noncomputable def c3163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0fecffb03efff703203fb3fdf3f43fdf0f73f13fc7ff133f4ffd
noncomputable def c3163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3163tl c3163tr
noncomputable def c3163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3163t⟩
theorem c3163tl_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163tl.values = true := by
  decide +kernel
theorem c3163tr_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163tr.values = true := by
  decide +kernel
theorem c3163t_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3163tl c3163tr (by decide +kernel) c3163tl_closed c3163tr_closed
noncomputable def c3163 : VerifiedNonhalting4 := ⟨c3163M,
  GhostNGram.check_neverHalts c3163M c3163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3163t_closed)⟩
noncomputable def c3164M : Machine 4 := unpackMachine4 1205548477
noncomputable def c3164tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3030ff0ffc03f000c0cf0f3c33f0
noncomputable def c3164tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4fccf3303cccf33fcc
noncomputable def c3164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3164tll c3164tlr
noncomputable def c3164trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fbffdc0cb3fd3fc7ff10ff4ffd
noncomputable def c3164trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccffefff83fec3f8cfef3fb3fe
noncomputable def c3164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3164trl c3164trr
noncomputable def c3164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3164tl c3164tr
noncomputable def c3164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3164t⟩
theorem c3164tll_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tll.values = true := by
  decide +kernel
theorem c3164tlr_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tlr.values = true := by
  decide +kernel
theorem c3164tl_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3164tll c3164tlr (by decide +kernel) c3164tll_closed c3164tlr_closed
theorem c3164trl_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164trl.values = true := by
  decide +kernel
theorem c3164trr_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164trr.values = true := by
  decide +kernel
theorem c3164tr_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3164trl c3164trr (by decide +kernel) c3164trl_closed c3164trr_closed
theorem c3164t_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3164tl c3164tr (by decide +kernel) c3164tl_closed c3164tr_closed
noncomputable def c3164 : VerifiedNonhalting4 := ⟨c3164M,
  GhostNGram.check_neverHalts c3164M c3164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3164t_closed)⟩
noncomputable def c3165M : Machine 4 := unpackMachine4 1205572477
noncomputable def c3165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf13f33fcc0f30cccf3333ccffc33f03fc3cf000c0cf00fc0c0c
noncomputable def c3165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03fb032c0fb0fe3ff43fdcff4ff10fc73f1ffc7ffd
noncomputable def c3165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3165tl c3165tr
noncomputable def c3165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3165t⟩
theorem c3165tl_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165tl.values = true := by
  decide +kernel
theorem c3165tr_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165tr.values = true := by
  decide +kernel
theorem c3165t_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3165tl c3165tr (by decide +kernel) c3165tl_closed c3165tr_closed
noncomputable def c3165 : VerifiedNonhalting4 := ⟨c3165M,
  GhostNGram.check_neverHalts c3165M c3165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3165t_closed)⟩
noncomputable def c3166M : Machine 4 := unpackMachine4 1205580477
noncomputable def c3166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13f30cccf333fccffc33f03fc3cf000c0cf00fc0c0c
noncomputable def c3166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cc0fec0cb03ec3fb3fd3ff7ff1cfc4ff10ff7ffd
noncomputable def c3166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3166tl c3166tr
noncomputable def c3166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3166t⟩
theorem c3166tl_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tl.values = true := by
  decide +kernel
theorem c3166tr_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tr.values = true := by
  decide +kernel
theorem c3166t_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3166tl c3166tr (by decide +kernel) c3166tl_closed c3166tr_closed
noncomputable def c3166 : VerifiedNonhalting4 := ⟨c3166M,
  GhostNGram.check_neverHalts c3166M c3166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3166t_closed)⟩
noncomputable def c3167M : Machine 4 := unpackMachine4 1208644477
noncomputable def c3167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4ccc00c0c0cf033ccc
noncomputable def c3167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb032cfc4ff1ffc703e
noncomputable def c3167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3167tl c3167tr
noncomputable def c3167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3167t⟩
theorem c3167tl_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167tl.values = true := by
  decide +kernel
theorem c3167tr_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167tr.values = true := by
  decide +kernel
theorem c3167t_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3167tl c3167tr (by decide +kernel) c3167tl_closed c3167tr_closed
noncomputable def c3167 : VerifiedNonhalting4 := ⟨c3167M,
  GhostNGram.check_neverHalts c3167M c3167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3167t_closed)⟩
noncomputable def c3168M : Machine 4 := unpackMachine4 15291844477
noncomputable def c3168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccff03f8ff2ffcb0fe0fcb0f1c0cbc0c00c0c0c03c73f2
noncomputable def c3168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3168t⟩
theorem c3168t_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168t.values = true := by
  decide +kernel
noncomputable def c3168 : VerifiedNonhalting4 := ⟨c3168M,
  GhostNGram.check_neverHalts c3168M c3168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3168t_closed)⟩
noncomputable def c3169M : Machine 4 := unpackMachine4 8895044477
noncomputable def c3169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c83f2c0cb0f100c80f23c3030ccc3300c00c000c30300f1
noncomputable def c3169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cff3303fccf0fcf3fe30cf0fe3fc80fe0ffb3f3
noncomputable def c3169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3169tl c3169tr
noncomputable def c3169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3169t⟩
theorem c3169tl_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169tl.values = true := by
  decide +kernel
theorem c3169tr_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169tr.values = true := by
  decide +kernel
theorem c3169t_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3169tl c3169tr (by decide +kernel) c3169tl_closed c3169tr_closed
noncomputable def c3169 : VerifiedNonhalting4 := ⟨c3169M,
  GhostNGram.check_neverHalts c3169M c3169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3169t_closed)⟩
noncomputable def c3170M : Machine 4 := unpackMachine4 15295044477
noncomputable def c3170tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff30ccc00c0c0cf033ccc
noncomputable def c3170tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fb03e03f8ff2c0c83f2cfcbff2
noncomputable def c3170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3170tll c3170tlr
noncomputable def c3170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffffcccff0fff3f3f3cc3f330cf3fe3ffbffe33ccff3
noncomputable def c3170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3170tl c3170tr
noncomputable def c3170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3170t⟩
theorem c3170tll_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170tll.values = true := by
  decide +kernel
theorem c3170tlr_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170tlr.values = true := by
  decide +kernel
theorem c3170tl_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3170tll c3170tlr (by decide +kernel) c3170tll_closed c3170tlr_closed
theorem c3170tr_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170tr.values = true := by
  decide +kernel
theorem c3170t_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3170tl c3170tr (by decide +kernel) c3170tl_closed c3170tr_closed
noncomputable def c3170 : VerifiedNonhalting4 := ⟨c3170M,
  GhostNGram.check_neverHalts c3170M c3170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3170t_closed)⟩
noncomputable def c3171M : Machine 4 := unpackMachine4 21695044477
noncomputable def c3171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcb0f1c0c83f2cf30fcc00c0c0c0f300f1
noncomputable def c3171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcff333ffcff30cc3f3c3f83fecffb3f3
noncomputable def c3171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3171tl c3171tr
noncomputable def c3171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3171t⟩
theorem c3171tl_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tl.values = true := by
  decide +kernel
theorem c3171tr_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tr.values = true := by
  decide +kernel
theorem c3171t_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3171tl c3171tr (by decide +kernel) c3171tl_closed c3171tr_closed
noncomputable def c3171 : VerifiedNonhalting4 := ⟨c3171M,
  GhostNGram.check_neverHalts c3171M c3171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3171t_closed)⟩
noncomputable def c3172M : Machine 4 := unpackMachine4 3778276477
noncomputable def c3172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdc0c800d03370cd00c40f100c0c3030330f1
noncomputable def c3172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c00f033f0cf0fcf3f330cc0f3c3ccff3
noncomputable def c3172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3172tl c3172tr
noncomputable def c3172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3172t⟩
theorem c3172tl_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172tl.values = true := by
  decide +kernel
theorem c3172tr_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172tr.values = true := by
  decide +kernel
theorem c3172t_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3172tl c3172tr (by decide +kernel) c3172tl_closed c3172tr_closed
noncomputable def c3172 : VerifiedNonhalting4 := ⟨c3172M,
  GhostNGram.check_neverHalts c3172M c3172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3172t_closed)⟩
noncomputable def c3173M : Machine 4 := unpackMachine4 3778292477
noncomputable def c3173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f032f3c400d30cc0f1c3c4c0c00c3030f030cf1
noncomputable def c3173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3173t⟩
theorem c3173t_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173t.values = true := by
  decide +kernel
noncomputable def c3173 : VerifiedNonhalting4 := ⟨c3173M,
  GhostNGram.check_neverHalts c3173M c3173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3173t_closed)⟩
noncomputable def c3174M : Machine 4 := unpackMachine4 3778388477
noncomputable def c3174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cb0fdc0f40fdc0c80f1c3c4c0c00c0c30c0c403d
noncomputable def c3174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff03c0cfc33fff230cf3f2f3c83f23fc8c0f
noncomputable def c3174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3174tl c3174tr
noncomputable def c3174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3174t⟩
theorem c3174tl_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174tl.values = true := by
  decide +kernel
theorem c3174tr_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174tr.values = true := by
  decide +kernel
theorem c3174t_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3174tl c3174tr (by decide +kernel) c3174tl_closed c3174tr_closed
noncomputable def c3174 : VerifiedNonhalting4 := ⟨c3174M,
  GhostNGram.check_neverHalts c3174M c3174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3174t_closed)⟩
noncomputable def c3175M : Machine 4 := unpackMachine4 5077444477
noncomputable def c3175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c00ef3c703230cc0f1c3c4c0c00c3030f030cf1
noncomputable def c3175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3175t⟩
theorem c3175t_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175t.values = true := by
  decide +kernel
noncomputable def c3175 : VerifiedNonhalting4 := ⟨c3175M,
  GhostNGram.check_neverHalts c3175M c3175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3175t_closed)⟩
noncomputable def c3176M : Machine 4 := unpackMachine4 8898252477
noncomputable def c3176tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3300c3033c0c3cc3f3000c0330ccc000c
noncomputable def c3176tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf3c40cdc3370f13c33f0c03c4cf1
noncomputable def c3176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c3176tll c3176tlr
noncomputable def c3176trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc3f2cfc8c33ccc80f200cb0320ccb0f2
noncomputable def c3176trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf3fccc0f3c3f0cf
noncomputable def c3176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3176trl c3176trr
noncomputable def c3176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3176tl c3176tr
noncomputable def c3176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3176t⟩
theorem c3176tll_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176tll.values = true := by
  decide +kernel
theorem c3176tlr_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176tlr.values = true := by
  decide +kernel
theorem c3176tl_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c3176tll c3176tlr (by decide +kernel) c3176tll_closed c3176tlr_closed
theorem c3176trl_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176trl.values = true := by
  decide +kernel
theorem c3176trr_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176trr.values = true := by
  decide +kernel
theorem c3176tr_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3176trl c3176trr (by decide +kernel) c3176trl_closed c3176trr_closed
theorem c3176t_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3176tl c3176tr (by decide +kernel) c3176tl_closed c3176tr_closed
noncomputable def c3176 : VerifiedNonhalting4 := ⟨c3176M,
  GhostNGram.check_neverHalts c3176M c3176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3176t_closed)⟩
noncomputable def c3177M : Machine 4 := unpackMachine4 8898260477
noncomputable def c3177t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf03334c032cc0cc00f1000c033300c030030d
noncomputable def c3177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c3177t⟩
theorem c3177t_closed : every (GhostNGram.checkLocal c3177M c3177S 2) c3177t.values = true := by
  decide +kernel
noncomputable def c3177 : VerifiedNonhalting4 := ⟨c3177M,
  GhostNGram.check_neverHalts c3177M c3177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3177t_closed)⟩
noncomputable def c3178M : Machine 4 := unpackMachine4 8898276477
noncomputable def c3178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cfcc000cc030330ccc0c3000c3030f0c0f30
noncomputable def c3178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337cf103370cd03c70f1cc30f0cfc30cf1
noncomputable def c3178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c3178tll c3178tlr
noncomputable def c3178trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcf3f230ccf3303cb0f2c0c8332ccc83f2
noncomputable def c3178trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f0cf333c3cfcc3cf0fc03cc0f0c3c0cf
noncomputable def c3178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c3178trl c3178trr
noncomputable def c3178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3178tl c3178tr
noncomputable def c3178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3178t⟩
theorem c3178tll_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tll.values = true := by
  decide +kernel
theorem c3178tlr_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tlr.values = true := by
  decide +kernel
theorem c3178tl_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c3178tll c3178tlr (by decide +kernel) c3178tll_closed c3178tlr_closed
theorem c3178trl_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178trl.values = true := by
  decide +kernel
theorem c3178trr_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178trr.values = true := by
  decide +kernel
theorem c3178tr_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c3178trl c3178trr (by decide +kernel) c3178trl_closed c3178trr_closed
theorem c3178t_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3178tl c3178tr (by decide +kernel) c3178tl_closed c3178tr_closed
noncomputable def c3178 : VerifiedNonhalting4 := ⟨c3178M,
  GhostNGram.check_neverHalts c3178M c3178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3178t_closed)⟩
noncomputable def c3179M : Machine 4 := unpackMachine4 8898292477
noncomputable def c3179tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3300c3033c0c3cc3f3000c0330ccc000c
noncomputable def c3179tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf3c40cdc3370f13c33f0c03c4cf1
noncomputable def c3179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c3179tll c3179tlr
noncomputable def c3179trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc3f2cfc8c33ccc80f200cb0320ccb0f2
noncomputable def c3179trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf3fccc0f3c3f0cf
noncomputable def c3179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3179trl c3179trr
noncomputable def c3179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3179tl c3179tr
noncomputable def c3179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3179t⟩
theorem c3179tll_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179tll.values = true := by
  decide +kernel
theorem c3179tlr_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179tlr.values = true := by
  decide +kernel
theorem c3179tl_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c3179tll c3179tlr (by decide +kernel) c3179tll_closed c3179tlr_closed
theorem c3179trl_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179trl.values = true := by
  decide +kernel
theorem c3179trr_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179trr.values = true := by
  decide +kernel
theorem c3179tr_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3179trl c3179trr (by decide +kernel) c3179trl_closed c3179trr_closed
theorem c3179t_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3179tl c3179tr (by decide +kernel) c3179tl_closed c3179tr_closed
noncomputable def c3179 : VerifiedNonhalting4 := ⟨c3179M,
  GhostNGram.check_neverHalts c3179M c3179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3179t_closed)⟩
noncomputable def c3180M : Machine 4 := unpackMachine4 8898300477
noncomputable def c3180tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30c0cf03000c3fc3ff0c030cf03cc3f300cc003030c3c30ccc3cf0
noncomputable def c3180tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc037cf100370f1fcc40f133c7331f0c4331c0c4f0cfc3003130c4f31
noncomputable def c3180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c3180tll c3180tlr
noncomputable def c3180trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc8032c0c8fcd0f373cdff34ccd03370cd3c37c0d0c3730dfc37ccd
noncomputable def c3180trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3cfcf3f0cf3c3c0cf333cff33ccccf3cfc80f2c3c83f230ccc0f
noncomputable def c3180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3180trl c3180trr
noncomputable def c3180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3180tl c3180tr
noncomputable def c3180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3180t⟩
theorem c3180tll_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180tll.values = true := by
  decide +kernel
theorem c3180tlr_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180tlr.values = true := by
  decide +kernel
theorem c3180tl_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c3180tll c3180tlr (by decide +kernel) c3180tll_closed c3180tlr_closed
theorem c3180trl_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180trl.values = true := by
  decide +kernel
theorem c3180trr_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180trr.values = true := by
  decide +kernel
theorem c3180tr_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3180trl c3180trr (by decide +kernel) c3180trl_closed c3180trr_closed
theorem c3180t_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3180tl c3180tr (by decide +kernel) c3180tl_closed c3180tr_closed
noncomputable def c3180 : VerifiedNonhalting4 := ⟨c3180M,
  GhostNGram.check_neverHalts c3180M c3180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3180t_closed)⟩
noncomputable def c3181M : Machine 4 := unpackMachine4 8898308477
noncomputable def c3181tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb18813853c016204e14f0aa8813853c8aa204e14f0002beb850c000000006000003eb8180000a000143000281387a8
noncomputable def c3181tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22ab01387d8545404e1f6231501387d82aac04e1f6005501387d88c6204e14f0aa8a7f853c8aa29fe14f0b1501387d8
noncomputable def c3181tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1449686959420) c3181tlll c3181tllr
noncomputable def c3181tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb15013ab748c54006add0aab001ab748aac006add0b15001ab748aac9fe1f60aab270cb748aac9c32dd1515001ab74
noncomputable def c3181tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22a8a70f8a9000a9c3e2a4058a70f8a92aa29c3e2a400057032818c5404eadd005561fab740000000ca04000270f915
noncomputable def c3181tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448747445108) c3181tlrl c3181tlrr
noncomputable def c3181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733139142616) c3181tll c3181tlr
noncomputable def c3181trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15157f0f8d98c549c3e3640557f0f8d92c55fc3e364b15270f8d954629c3e2a6318a70f8a901549c3e365515270f8d9
noncomputable def c3181trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22ab0000eea8c540027b8805561f5ee2545404ffb88b150009ee201540000e0800061f238255ac04e3ac95150009ee2
noncomputable def c3181trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2410952063193) c3181trll c3181trlr
noncomputable def c3181trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x156e8000d270154002707c00061f5c1f8aba000349d56e80004838aac0027ba8aab270feea2a8e000120ed6e8000483
noncomputable def c3181trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8aba00275fd56b0009c7755ac04ff1dcaab0009c77000e9c3eb2caaea70fd57b5ba0027f8e2ab0009c77
noncomputable def c3181trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1472772408895) c3181trrl c3181trrr
noncomputable def c3181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471831609066) c3181trl c3181trr
noncomputable def c3181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762531870889) c3181tl c3181tr
noncomputable def c3181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x27e9fe1f5c0138c3ea9c3c0048000), (unpackWindows 15 3 5 0xab5a2ab15568c62a8c4b18c5512aa202c63152a2a2c5402a80028000), c3181t⟩
theorem c3181tlll_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tlll.values = true := by
  decide +kernel
theorem c3181tllr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tllr.values = true := by
  decide +kernel
theorem c3181tll_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1449686959420) c3181tlll c3181tllr (by decide +kernel) c3181tlll_closed c3181tllr_closed
theorem c3181tlrl_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tlrl.values = true := by
  decide +kernel
theorem c3181tlrr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tlrr.values = true := by
  decide +kernel
theorem c3181tlr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448747445108) c3181tlrl c3181tlrr (by decide +kernel) c3181tlrl_closed c3181tlrr_closed
theorem c3181tl_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733139142616) c3181tll c3181tlr (by decide +kernel) c3181tll_closed c3181tlr_closed
theorem c3181trll_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181trll.values = true := by
  decide +kernel
theorem c3181trlr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181trlr.values = true := by
  decide +kernel
theorem c3181trl_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2410952063193) c3181trll c3181trlr (by decide +kernel) c3181trll_closed c3181trlr_closed
theorem c3181trrl_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181trrl.values = true := by
  decide +kernel
theorem c3181trrr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181trrr.values = true := by
  decide +kernel
theorem c3181trr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1472772408895) c3181trrl c3181trrr (by decide +kernel) c3181trrl_closed c3181trrr_closed
theorem c3181tr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471831609066) c3181trl c3181trr (by decide +kernel) c3181trl_closed c3181trr_closed
theorem c3181t_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762531870889) c3181tl c3181tr (by decide +kernel) c3181tl_closed c3181tr_closed
noncomputable def c3181 : VerifiedNonhalting4 := ⟨c3181M,
  GhostNGram.check_neverHalts c3181M c3181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3181t_closed)⟩
noncomputable def c3182M : Machine 4 := unpackMachine4 8898316477
noncomputable def c3182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c3cc0330ccc0c3000c3030f0c3f30
noncomputable def c3182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc80f2c0cbccd00c8332c337cf103370f1fc300f133c4ccd
noncomputable def c3182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c3182tll c3182tlr
noncomputable def c3182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3f3cf0f333cc3f3fccf3333cccc330fcb3f20ccc0f3
noncomputable def c3182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3ff0f033f30f303c30f3c3f0cf
noncomputable def c3182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c3182trl c3182trr
noncomputable def c3182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3182tl c3182tr
noncomputable def c3182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3182t⟩
theorem c3182tll_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182tll.values = true := by
  decide +kernel
theorem c3182tlr_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182tlr.values = true := by
  decide +kernel
theorem c3182tl_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c3182tll c3182tlr (by decide +kernel) c3182tll_closed c3182tlr_closed
theorem c3182trl_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182trl.values = true := by
  decide +kernel
theorem c3182trr_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182trr.values = true := by
  decide +kernel
theorem c3182tr_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c3182trl c3182trr (by decide +kernel) c3182trl_closed c3182trr_closed
theorem c3182t_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3182tl c3182tr (by decide +kernel) c3182tl_closed c3182tr_closed
noncomputable def c3182 : VerifiedNonhalting4 := ⟨c3182M,
  GhostNGram.check_neverHalts c3182M c3182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3182t_closed)⟩
noncomputable def c3183M : Machine 4 := unpackMachine4 8898332477
noncomputable def c3183tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3300c3033c0c3cc3f3000c0330ccc000c
noncomputable def c3183tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf3c40fdc3f70f13c33f0c03c4cf1
noncomputable def c3183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c3183tll c3183tlr
noncomputable def c3183trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc3f2cfc8c33ccc80f200cb0320ccb0f2
noncomputable def c3183trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf3fccc0f3c3f0cf
noncomputable def c3183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3183trl c3183trr
noncomputable def c3183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3183tl c3183tr
noncomputable def c3183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3183t⟩
theorem c3183tll_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183tll.values = true := by
  decide +kernel
theorem c3183tlr_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183tlr.values = true := by
  decide +kernel
theorem c3183tl_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c3183tll c3183tlr (by decide +kernel) c3183tll_closed c3183tlr_closed
theorem c3183trl_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183trl.values = true := by
  decide +kernel
theorem c3183trr_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183trr.values = true := by
  decide +kernel
theorem c3183tr_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3183trl c3183trr (by decide +kernel) c3183trl_closed c3183trr_closed
theorem c3183t_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3183tl c3183tr (by decide +kernel) c3183tl_closed c3183tr_closed
noncomputable def c3183 : VerifiedNonhalting4 := ⟨c3183M,
  GhostNGram.check_neverHalts c3183M c3183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3183t_closed)⟩
noncomputable def c3184M : Machine 4 := unpackMachine4 8898340477
noncomputable def c3184tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf400f13c3c7f0f1fccc0300c000c033303ccc3f00c
noncomputable def c3184tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033fc032cc0ccc0cf3f3f7fcfdfccf40cfd0f3f4c032
noncomputable def c3184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c3184tl c3184tr
noncomputable def c3184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c3184t⟩
theorem c3184tl_closed : every (GhostNGram.checkLocal c3184M c3184S 2) c3184tl.values = true := by
  decide +kernel
theorem c3184tr_closed : every (GhostNGram.checkLocal c3184M c3184S 2) c3184tr.values = true := by
  decide +kernel
theorem c3184t_closed : every (GhostNGram.checkLocal c3184M c3184S 2) c3184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c3184tl c3184tr (by decide +kernel) c3184tl_closed c3184tr_closed
noncomputable def c3184 : VerifiedNonhalting4 := ⟨c3184M,
  GhostNGram.check_neverHalts c3184M c3184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3184t_closed)⟩
noncomputable def c3185M : Machine 4 := unpackMachine4 8898356477
noncomputable def c3185tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3300c3033c0c3cc3f3000c0330ccc000c
noncomputable def c3185tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdc3c4cf13c33f0c03c7cf1
noncomputable def c3185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c3185tll c3185tlr
noncomputable def c3185trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3f230ccf3303cb0f2c0c8332ccc83f2
noncomputable def c3185trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cffc3c0cf303fc0f3c3f0cf
noncomputable def c3185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3185trl c3185trr
noncomputable def c3185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3185tl c3185tr
noncomputable def c3185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3185t⟩
theorem c3185tll_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185tll.values = true := by
  decide +kernel
theorem c3185tlr_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185tlr.values = true := by
  decide +kernel
theorem c3185tl_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c3185tll c3185tlr (by decide +kernel) c3185tll_closed c3185tlr_closed
theorem c3185trl_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185trl.values = true := by
  decide +kernel
theorem c3185trr_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185trr.values = true := by
  decide +kernel
theorem c3185tr_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3185trl c3185trr (by decide +kernel) c3185trl_closed c3185trr_closed
theorem c3185t_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3185tl c3185tr (by decide +kernel) c3185tl_closed c3185tr_closed
noncomputable def c3185 : VerifiedNonhalting4 := ⟨c3185M,
  GhostNGram.check_neverHalts c3185M c3185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3185t_closed)⟩
noncomputable def c3186M : Machine 4 := unpackMachine4 8898388477
noncomputable def c3186tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x546204e14f22a8813853c046204e14f000281387a800000000600002800050c000187d2c70008813853c
noncomputable def c3186tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c9fe1f6000b01387d88aac04e1f6151501387d800229fe14f22a8a7f853c045404e1f6231501387d8
noncomputable def c3186tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411759633724) c3186tlll c3186tllr
noncomputable def c3186tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9c3e365518a70f8a98c629c3e2a62a8a70f8a900009c3e654008a70f8a904629c3e2a6315013ab74045404eadd1515013ab748c54006add000b270cb740454006add1515001ab748aac006add00000003281
noncomputable def c3186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382406584280) c3186tll c3186tlr
noncomputable def c3186trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8aac0003ba8115013fee2545404ffb895150009ee2002c9c3fb481150009ee28c540027b8800061f33828c55fc3e36405500003820455fc3e365515270f8d98c549c3e3640007f0f8d95455fc3e36416b0138eb2
noncomputable def c3186trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8aba00275fc16b013fc7755ac04ff1dc16b0009c77b5ba0027f8e2ab0009c7755ac00271dc16e813863f8aba000349d56e8000d27b5ba000120e2ab0009eea2a8e000120d56e80004830154002707c003a70fa4f
noncomputable def c3186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471831609066) c3186trl c3186trr
noncomputable def c3186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74397579481) c3186tl c3186tr
noncomputable def c3186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9fa7f802709c3c0048000), (unpackWindows 15 3 5 0xab5816b4556002d18c551882318aa200463152a2a045402a80028000), c3186t⟩
theorem c3186tlll_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186tlll.values = true := by
  decide +kernel
theorem c3186tllr_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186tllr.values = true := by
  decide +kernel
theorem c3186tll_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411759633724) c3186tlll c3186tllr (by decide +kernel) c3186tlll_closed c3186tllr_closed
theorem c3186tlr_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186tlr.values = true := by
  decide +kernel
theorem c3186tl_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382406584280) c3186tll c3186tlr (by decide +kernel) c3186tll_closed c3186tlr_closed
theorem c3186trl_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186trl.values = true := by
  decide +kernel
theorem c3186trr_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186trr.values = true := by
  decide +kernel
theorem c3186tr_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471831609066) c3186trl c3186trr (by decide +kernel) c3186trl_closed c3186trr_closed
theorem c3186t_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74397579481) c3186tl c3186tr (by decide +kernel) c3186tl_closed c3186tr_closed
noncomputable def c3186 : VerifiedNonhalting4 := ⟨c3186M,
  GhostNGram.check_neverHalts c3186M c3186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3186t_closed)⟩
noncomputable def c3187M : Machine 4 := unpackMachine4 8898396477
noncomputable def c3187tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ccc3300c3033c0c3cc3f3000c0330ccc000c
noncomputable def c3187tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0fd33f7cfd33c7cf1fc300f1c3c40fd
noncomputable def c3187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c3187tll c3187tlr
noncomputable def c3187trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfccc333ccccf3c3c83f20ccb33203cb3f2
noncomputable def c3187trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf033f0cfffccc0f3c3cccf
noncomputable def c3187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3187trl c3187trr
noncomputable def c3187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3187tl c3187tr
noncomputable def c3187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3187t⟩
theorem c3187tll_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tll.values = true := by
  decide +kernel
theorem c3187tlr_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tlr.values = true := by
  decide +kernel
theorem c3187tl_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c3187tll c3187tlr (by decide +kernel) c3187tll_closed c3187tlr_closed
theorem c3187trl_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187trl.values = true := by
  decide +kernel
theorem c3187trr_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187trr.values = true := by
  decide +kernel
theorem c3187tr_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3187trl c3187trr (by decide +kernel) c3187trl_closed c3187trr_closed
theorem c3187t_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3187tl c3187tr (by decide +kernel) c3187tl_closed c3187tr_closed
noncomputable def c3187 : VerifiedNonhalting4 := ⟨c3187M,
  GhostNGram.check_neverHalts c3187M c3187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3187t_closed)⟩
noncomputable def c3188M : Machine 4 := unpackMachine4 10178260477
noncomputable def c3188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4331ccc4f31f3c0c0c00c0c3033c0031
noncomputable def c3188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f03230cc0cf0f373cd00340cdc334fcd
noncomputable def c3188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3188tl c3188tr
noncomputable def c3188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3188t⟩
theorem c3188tl_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tl.values = true := by
  decide +kernel
theorem c3188tr_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tr.values = true := by
  decide +kernel
theorem c3188t_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3188tl c3188tr (by decide +kernel) c3188tl_closed c3188tr_closed
noncomputable def c3188 : VerifiedNonhalting4 := ⟨c3188M,
  GhostNGram.check_neverHalts c3188M c3188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3188t_closed)⟩
noncomputable def c3189M : Machine 4 := unpackMachine4 10178292477
noncomputable def c3189tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3033c0c3fc0cf0f3c3ff03cc0330ccc0c3000c3030f0c3f30
noncomputable def c3189tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xdc034cf103c70f1f3c73313cc7f0ccc30f0c0cc7f31
noncomputable def c3189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c3189tll c3189tlr
noncomputable def c3189trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cb0323f37fcdcccbccd0f370cdcc340cd33373cd
noncomputable def c3189trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3cff3303cf33cfc8c3333ccf0f
noncomputable def c3189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3189trl c3189trr
noncomputable def c3189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c3189tl c3189tr
noncomputable def c3189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3189t⟩
theorem c3189tll_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tll.values = true := by
  decide +kernel
theorem c3189tlr_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tlr.values = true := by
  decide +kernel
theorem c3189tl_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c3189tll c3189tlr (by decide +kernel) c3189tll_closed c3189tlr_closed
theorem c3189trl_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189trl.values = true := by
  decide +kernel
theorem c3189trr_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189trr.values = true := by
  decide +kernel
theorem c3189tr_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3189trl c3189trr (by decide +kernel) c3189trl_closed c3189trr_closed
theorem c3189t_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c3189tl c3189tr (by decide +kernel) c3189tl_closed c3189tr_closed
noncomputable def c3189 : VerifiedNonhalting4 := ⟨c3189M,
  GhostNGram.check_neverHalts c3189M c3189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3189t_closed)⟩
noncomputable def c3190M : Machine 4 := unpackMachine4 10178340477
noncomputable def c3190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4331ccc4f31f3c0c0c00c3c3033c3c31
noncomputable def c3190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33fffdc0c8c330ff73fdf0f4cfdf3f4ffd
noncomputable def c3190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3190tl c3190tr
noncomputable def c3190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3190t⟩
theorem c3190tl_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tl.values = true := by
  decide +kernel
theorem c3190tr_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tr.values = true := by
  decide +kernel
theorem c3190t_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3190tl c3190tr (by decide +kernel) c3190tl_closed c3190tr_closed
noncomputable def c3190 : VerifiedNonhalting4 := ⟨c3190M,
  GhostNGram.check_neverHalts c3190M c3190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3190t_closed)⟩
noncomputable def c3191M : Machine 4 := unpackMachine4 11477444477
noncomputable def c3191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3b30330ccc8cf320fcc800f1300c8300c000c00c300f030cc32
noncomputable def c3191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f3c3fcf3033ccccf0cf3cf3f3cffccfcf3cfcccf0f3ccfccfff3
noncomputable def c3191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c3191tl c3191tr
noncomputable def c3191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c3191t⟩
theorem c3191tl_closed : every (GhostNGram.checkLocal c3191M c3191S 2) c3191tl.values = true := by
  decide +kernel
theorem c3191tr_closed : every (GhostNGram.checkLocal c3191M c3191S 2) c3191tr.values = true := by
  decide +kernel
theorem c3191t_closed : every (GhostNGram.checkLocal c3191M c3191S 2) c3191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c3191tl c3191tr (by decide +kernel) c3191tl_closed c3191tr_closed
noncomputable def c3191 : VerifiedNonhalting4 := ⟨c3191M,
  GhostNGram.check_neverHalts c3191M c3191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3191t_closed)⟩
noncomputable def c3192M : Machine 4 := unpackMachine4 16578276477
noncomputable def c3192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33370f13034c3100c3c3030300f1
noncomputable def c3192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fc0ccc3333cc0ff
noncomputable def c3192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3192tl c3192tr
noncomputable def c3192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3192t⟩
theorem c3192tl_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192tl.values = true := by
  decide +kernel
theorem c3192tr_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192tr.values = true := by
  decide +kernel
theorem c3192t_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3192tl c3192tr (by decide +kernel) c3192tl_closed c3192tr_closed
noncomputable def c3192 : VerifiedNonhalting4 := ⟨c3192M,
  GhostNGram.check_neverHalts c3192M c3192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3192t_closed)⟩
noncomputable def c3193M : Machine 4 := unpackMachine4 16578316477
noncomputable def c3193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d33370f133c7cf1f030c3100c3c3030300f1
noncomputable def c3193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcf3ffcfc0ffc0fc33fc0c8c3300ff33f
noncomputable def c3193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3193tl c3193tr
noncomputable def c3193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3193t⟩
theorem c3193tl_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193tl.values = true := by
  decide +kernel
theorem c3193tr_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193tr.values = true := by
  decide +kernel
theorem c3193t_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3193tl c3193tr (by decide +kernel) c3193tl_closed c3193tr_closed
noncomputable def c3193 : VerifiedNonhalting4 := ⟨c3193M,
  GhostNGram.check_neverHalts c3193M c3193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3193t_closed)⟩
noncomputable def c3194M : Machine 4 := unpackMachine4 21698260477
noncomputable def c3194t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33033303fc0fcd0033403cd300c80031003c433f0000c030300c030000d
noncomputable def c3194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c3194t⟩
theorem c3194t_closed : every (GhostNGram.checkLocal c3194M c3194S 2) c3194t.values = true := by
  decide +kernel
noncomputable def c3194 : VerifiedNonhalting4 := ⟨c3194M,
  GhostNGram.check_neverHalts c3194M c3194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3194t_closed)⟩
noncomputable def c3195M : Machine 4 := unpackMachine4 21698300477
noncomputable def c3195t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fc0fcd300cb30330c0300f31000c033f00ffc000f1
noncomputable def c3195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3195t⟩
theorem c3195t_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195t.values = true := by
  decide +kernel
noncomputable def c3195 : VerifiedNonhalting4 := ⟨c3195M,
  GhostNGram.check_neverHalts c3195M c3195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3195t_closed)⟩
noncomputable def c3196M : Machine 4 := unpackMachine4 21698316477
noncomputable def c3196t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc0ff03ccc0cf300fcc0fcd300c8300c000c033f0003c73033
noncomputable def c3196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c3196t⟩
theorem c3196t_closed : every (GhostNGram.checkLocal c3196M c3196S 2) c3196t.values = true := by
  decide +kernel
noncomputable def c3196 : VerifiedNonhalting4 := ⟨c3196M,
  GhostNGram.check_neverHalts c3196M c3196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3196t_closed)⟩
noncomputable def c3197M : Machine 4 := unpackMachine4 21698340477
noncomputable def c3197t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0ccc0ff03ff7f0fd0cff4c032fc0f7f031003c433f0000c3f0300c030f0fd
noncomputable def c3197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c3197t⟩
theorem c3197t_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197t.values = true := by
  decide +kernel
noncomputable def c3197 : VerifiedNonhalting4 := ⟨c3197M,
  GhostNGram.check_neverHalts c3197M c3197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3197t_closed)⟩
noncomputable def c3198M : Machine 4 := unpackMachine4 21698396477
noncomputable def c3198t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff300cb303303fcc00f1000c033f00c0300ffd
noncomputable def c3198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3198t⟩
theorem c3198t_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198t.values = true := by
  decide +kernel
noncomputable def c3198 : VerifiedNonhalting4 := ⟨c3198M,
  GhostNGram.check_neverHalts c3198M c3198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3198t_closed)⟩
noncomputable def c3199M : Machine 4 := unpackMachine4 22981444477
noncomputable def c3199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30cc0ffc0c8ff1ffc700e0fc40f1c3c4ccc00c0c0cf3333f1
noncomputable def c3199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3199t⟩
theorem c3199t_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199t.values = true := by
  decide +kernel
noncomputable def c3199 : VerifiedNonhalting4 := ⟨c3199M,
  GhostNGram.check_neverHalts c3199M c3199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3199t_closed)⟩
noncomputable def c3200M : Machine 4 := unpackMachine4 22987844477
noncomputable def c3200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3303ff032ffc4032c03b3f1c3c43f1f3300303030ccc03c4ff1
noncomputable def c3200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3200t⟩
theorem c3200t_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200t.values = true := by
  decide +kernel
noncomputable def c3200 : VerifiedNonhalting4 := ⟨c3200M,
  GhostNGram.check_neverHalts c3200M c3200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3200t_closed)⟩
noncomputable def c3201M : Machine 4 := unpackMachine4 23023044477
noncomputable def c3201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30cc0ffc0c8ff1ffc703e0fc40f1c3c4ccc00c0c0cf3333f1
noncomputable def c3201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3201t⟩
theorem c3201t_closed : every (GhostNGram.checkLocal c3201M c3201S 1) c3201t.values = true := by
  decide +kernel
noncomputable def c3201 : VerifiedNonhalting4 := ⟨c3201M,
  GhostNGram.check_neverHalts c3201M c3201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3201t_closed)⟩
noncomputable def c3202M : Machine 4 := unpackMachine4 23032644477
noncomputable def c3202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4ccc00c0c0cf033ccc
noncomputable def c3202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3303ff032cfc4ff1ffc703e
noncomputable def c3202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3202tl c3202tr
noncomputable def c3202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3202t⟩
theorem c3202tl_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202tl.values = true := by
  decide +kernel
theorem c3202tr_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202tr.values = true := by
  decide +kernel
theorem c3202t_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3202tl c3202tr (by decide +kernel) c3202tl_closed c3202tr_closed
noncomputable def c3202 : VerifiedNonhalting4 := ⟨c3202M,
  GhostNGram.check_neverHalts c3202M c3202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3202t_closed)⟩
noncomputable def c3203M : Machine 4 := unpackMachine4 79372477
noncomputable def c3203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703200380cc00c0cf030300f1
noncomputable def c3203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3203t⟩
theorem c3203t_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203t.values = true := by
  decide +kernel
noncomputable def c3203 : VerifiedNonhalting4 := ⟨c3203M,
  GhostNGram.check_neverHalts c3203M c3203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3203t_closed)⟩
noncomputable def c3204M : Machine 4 := unpackMachine4 143372477
noncomputable def c3204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f100c40f133300ccc333ccc0030cf0f3c00f000c0c30c3c0c0c
noncomputable def c3204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038003c0cbfcd00c800ecf370cd0f37ff1cfc4ff10334fcd
noncomputable def c3204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3204tl c3204tr
noncomputable def c3204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3204t⟩
theorem c3204tl_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204tl.values = true := by
  decide +kernel
theorem c3204tr_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204tr.values = true := by
  decide +kernel
theorem c3204t_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3204tl c3204tr (by decide +kernel) c3204tl_closed c3204tr_closed
noncomputable def c3204 : VerifiedNonhalting4 := ⟨c3204M,
  GhostNGram.check_neverHalts c3204M c3204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3204t_closed)⟩
noncomputable def c3205M : Machine 4 := unpackMachine4 207372477
noncomputable def c3205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c330cccf333cf030330f000c00f033c00cc
noncomputable def c3205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03800300cb032003b3cd3f37ff1cfc4ff10f37fcd
noncomputable def c3205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3205tl c3205tr
noncomputable def c3205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3205t⟩
theorem c3205tl_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205tl.values = true := by
  decide +kernel
theorem c3205tr_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205tr.values = true := by
  decide +kernel
theorem c3205t_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3205tl c3205tr (by decide +kernel) c3205tl_closed c3205tr_closed
noncomputable def c3205 : VerifiedNonhalting4 := ⟨c3205M,
  GhostNGram.check_neverHalts c3205M c3205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3205t_closed)⟩
noncomputable def c3206M : Machine 4 := unpackMachine4 271372477
noncomputable def c3206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703200380cc00c0cf030300f1
noncomputable def c3206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3206t⟩
theorem c3206t_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206t.values = true := by
  decide +kernel
noncomputable def c3206 : VerifiedNonhalting4 := ⟨c3206M,
  GhostNGram.check_neverHalts c3206M c3206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3206t_closed)⟩
noncomputable def c3207M : Machine 4 := unpackMachine4 399372477
noncomputable def c3207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703200380cc00c0cf030300f1
noncomputable def c3207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3207t⟩
theorem c3207t_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207t.values = true := by
  decide +kernel
noncomputable def c3207 : VerifiedNonhalting4 := ⟨c3207M,
  GhostNGram.check_neverHalts c3207M c3207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3207t_closed)⟩
noncomputable def c3208M : Machine 4 := unpackMachine4 463372477
noncomputable def c3208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf100c703133300ccc333ccc0030cf0f3c00f000c0c30c3c0c0c
noncomputable def c3208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003b00e00c8fcdff370320f340cdc334ff10fc73f1ffc73cd
noncomputable def c3208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3208tl c3208tr
noncomputable def c3208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3208t⟩
theorem c3208tl_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tl.values = true := by
  decide +kernel
theorem c3208tr_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tr.values = true := by
  decide +kernel
theorem c3208t_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3208tl c3208tr (by decide +kernel) c3208tl_closed c3208tr_closed
noncomputable def c3208 : VerifiedNonhalting4 := ⟨c3208M,
  GhostNGram.check_neverHalts c3208M c3208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3208t_closed)⟩
noncomputable def c3209M : Machine 4 := unpackMachine4 527372477
noncomputable def c3209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c330cccf333cf030330f000c00f033c00cc
noncomputable def c3209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03800300cb032003b3cd3f37ff1cfc4ff10f37fcd
noncomputable def c3209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3209tl c3209tr
noncomputable def c3209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3209t⟩
theorem c3209tl_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209tl.values = true := by
  decide +kernel
theorem c3209tr_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209tr.values = true := by
  decide +kernel
theorem c3209t_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3209tl c3209tr (by decide +kernel) c3209tl_closed c3209tr_closed
noncomputable def c3209 : VerifiedNonhalting4 := ⟨c3209M,
  GhostNGram.check_neverHalts c3209M c3209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3209t_closed)⟩
noncomputable def c3210M : Machine 4 := unpackMachine4 591372477
noncomputable def c3210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703200380cc00c0cf030300f1
noncomputable def c3210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3210t⟩
theorem c3210t_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210t.values = true := by
  decide +kernel
noncomputable def c3210 : VerifiedNonhalting4 := ⟨c3210M,
  GhostNGram.check_neverHalts c3210M c3210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3210t_closed)⟩
noncomputable def c3211M : Machine 4 := unpackMachine4 719372477
noncomputable def c3211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f133300ccc333ccc0030cf0f3c00f000c0c30c3c0c0c
noncomputable def c3211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038033c0cbfcd00c800ecf370cd0f37ff1cfc4ff10334fcd
noncomputable def c3211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3211tl c3211tr
noncomputable def c3211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3211t⟩
theorem c3211tl_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211tl.values = true := by
  decide +kernel
theorem c3211tr_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211tr.values = true := by
  decide +kernel
theorem c3211t_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3211tl c3211tr (by decide +kernel) c3211tl_closed c3211tr_closed
noncomputable def c3211 : VerifiedNonhalting4 := ⟨c3211M,
  GhostNGram.check_neverHalts c3211M c3211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3211t_closed)⟩
noncomputable def c3212M : Machine 4 := unpackMachine4 783372477
noncomputable def c3212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f130c40f133300ccc333cccc030cf0f3c00f000c3c30c3c0c0c
noncomputable def c3212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038033c0cbfcd00c800ecf37ccd0f37ff1cfc4ff13334fcd
noncomputable def c3212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3212tl c3212tr
noncomputable def c3212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3212t⟩
theorem c3212tl_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212tl.values = true := by
  decide +kernel
theorem c3212tr_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212tr.values = true := by
  decide +kernel
theorem c3212t_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3212tl c3212tr (by decide +kernel) c3212tl_closed c3212tr_closed
noncomputable def c3212 : VerifiedNonhalting4 := ⟨c3212M,
  GhostNGram.check_neverHalts c3212M c3212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3212t_closed)⟩
noncomputable def c3213M : Machine 4 := unpackMachine4 847372477
noncomputable def c3213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf03230c800e03300f100c0cf030303cd
noncomputable def c3213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3213t⟩
theorem c3213t_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213t.values = true := by
  decide +kernel
noncomputable def c3213 : VerifiedNonhalting4 := ⟨c3213M,
  GhostNGram.check_neverHalts c3213M c3213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3213t_closed)⟩
noncomputable def c3214M : Machine 4 := unpackMachine4 911372477
noncomputable def c3214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c70cc03c4c0c00c0cf0f3c00cc
noncomputable def c3214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cf032cf34fcdff3400e
noncomputable def c3214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3214tl c3214tr
noncomputable def c3214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3214t⟩
theorem c3214tl_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214tl.values = true := by
  decide +kernel
theorem c3214tr_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214tr.values = true := by
  decide +kernel
theorem c3214t_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3214tl c3214tr (by decide +kernel) c3214tl_closed c3214tr_closed
noncomputable def c3214 : VerifiedNonhalting4 := ⟨c3214M,
  GhostNGram.check_neverHalts c3214M c3214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3214t_closed)⟩
noncomputable def c3215M : Machine 4 := unpackMachine4 1039372477
noncomputable def c3215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c330cccf333cf030330f000c00f033c00cc
noncomputable def c3215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cffcdc0c800e0f373cdcfc4ff1ffc4fcd
noncomputable def c3215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3215tl c3215tr
noncomputable def c3215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3215t⟩
theorem c3215tl_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tl.values = true := by
  decide +kernel
theorem c3215tr_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tr.values = true := by
  decide +kernel
theorem c3215t_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3215tl c3215tr (by decide +kernel) c3215tl_closed c3215tr_closed
noncomputable def c3215 : VerifiedNonhalting4 := ⟨c3215M,
  GhostNGram.check_neverHalts c3215M c3215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3215t_closed)⟩
noncomputable def c3216M : Machine 4 := unpackMachine4 1103372477
noncomputable def c3216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f3703200380cc00c0cf030300f1
noncomputable def c3216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3216t⟩
theorem c3216t_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216t.values = true := by
  decide +kernel
noncomputable def c3216 : VerifiedNonhalting4 := ⟨c3216M,
  GhostNGram.check_neverHalts c3216M c3216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3216t_closed)⟩
noncomputable def c3217M : Machine 4 := unpackMachine4 1231372477
noncomputable def c3217t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3000380033003cc00f100f34300c000c030f000330c032
noncomputable def c3217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c3217t⟩
theorem c3217t_closed : every (GhostNGram.checkLocal c3217M c3217S 2) c3217t.values = true := by
  decide +kernel
noncomputable def c3217 : VerifiedNonhalting4 := ⟨c3217M,
  GhostNGram.check_neverHalts c3217M c3217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3217t_closed)⟩
noncomputable def c3218M : Machine 4 := unpackMachine4 287372477
noncomputable def c3218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703200380cc00c0cf030300f1
noncomputable def c3218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3218t⟩
theorem c3218t_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218t.values = true := by
  decide +kernel
noncomputable def c3218 : VerifiedNonhalting4 := ⟨c3218M,
  GhostNGram.check_neverHalts c3218M c3218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3218t_closed)⟩
noncomputable def c3219M : Machine 4 := unpackMachine4 543372477
noncomputable def c3219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03c038003c0c83cd00c800e03c40cc3330cf000c00f030303f1
noncomputable def c3219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3219t⟩
theorem c3219t_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219t.values = true := by
  decide +kernel
noncomputable def c3219 : VerifiedNonhalting4 := ⟨c3219M,
  GhostNGram.check_neverHalts c3219M c3219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3219t_closed)⟩
noncomputable def c3220M : Machine 4 := unpackMachine4 607372477
noncomputable def c3220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703200380cc00c0cf030300f1
noncomputable def c3220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3220t⟩
theorem c3220t_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220t.values = true := by
  decide +kernel
noncomputable def c3220 : VerifiedNonhalting4 := ⟨c3220M,
  GhostNGram.check_neverHalts c3220M c3220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3220t_closed)⟩
noncomputable def c3221M : Machine 4 := unpackMachine4 927372477
noncomputable def c3221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc3300f1c3c4c0c00c0cf0f3c00cc
noncomputable def c3221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cc00e3f37fcdc0c8033
noncomputable def c3221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c3221tl c3221tr
noncomputable def c3221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3221t⟩
theorem c3221tl_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221tl.values = true := by
  decide +kernel
theorem c3221tr_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221tr.values = true := by
  decide +kernel
theorem c3221t_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c3221tl c3221tr (by decide +kernel) c3221tl_closed c3221tr_closed
noncomputable def c3221 : VerifiedNonhalting4 := ⟨c3221M,
  GhostNGram.check_neverHalts c3221M c3221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3221t_closed)⟩
noncomputable def c3222M : Machine 4 := unpackMachine4 1183372477
noncomputable def c3222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33320f3703203c43cc3f303f10330c0c3c303f000c0cf03fc0ccc
noncomputable def c3222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf3300cc3cecf38c33033830ecc3800ec3cb3f2c03b0ce
noncomputable def c3222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3222tl c3222tr
noncomputable def c3222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3222t⟩
theorem c3222tl_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tl.values = true := by
  decide +kernel
theorem c3222tr_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tr.values = true := by
  decide +kernel
theorem c3222t_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3222tl c3222tr (by decide +kernel) c3222tl_closed c3222tr_closed
noncomputable def c3222 : VerifiedNonhalting4 := ⟨c3222M,
  GhostNGram.check_neverHalts c3222M c3222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3222t_closed)⟩
noncomputable def c3223M : Machine 4 := unpackMachine4 1247372477
noncomputable def c3223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c83cc03c43cd3030f0c00c0cf03fc00cc
noncomputable def c3223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30c380cec3cb3f200383ce
noncomputable def c3223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3223tl c3223tr
noncomputable def c3223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3223t⟩
theorem c3223tl_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tl.values = true := by
  decide +kernel
theorem c3223tr_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tr.values = true := by
  decide +kernel
theorem c3223t_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3223tl c3223tr (by decide +kernel) c3223tl_closed c3223tr_closed
noncomputable def c3223 : VerifiedNonhalting4 := ⟨c3223M,
  GhostNGram.check_neverHalts c3223M c3223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3223t_closed)⟩
noncomputable def c3224M : Machine 4 := unpackMachine4 111372477
noncomputable def c3224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0300ccc333cf000c303033c0c0c
noncomputable def c3224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03ff3703200fb3cd33c7cf10f34fcd
noncomputable def c3224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3224tl c3224tr
noncomputable def c3224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3224t⟩
theorem c3224tl_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224tl.values = true := by
  decide +kernel
theorem c3224tr_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224tr.values = true := by
  decide +kernel
theorem c3224t_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3224tl c3224tr (by decide +kernel) c3224tl_closed c3224tr_closed
noncomputable def c3224 : VerifiedNonhalting4 := ⟨c3224M,
  GhostNGram.check_neverHalts c3224M c3224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3224t_closed)⟩
noncomputable def c3225M : Machine 4 := unpackMachine4 175372477
noncomputable def c3225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1c0c40f133300ccc333ccc0030cf0f3c00f000c0c30c3c0c0c
noncomputable def c3225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c03c0cbfcd00c803ecf370cd0f37ff1cfc4ff10334fcd
noncomputable def c3225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3225tl c3225tr
noncomputable def c3225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3225t⟩
theorem c3225tl_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225tl.values = true := by
  decide +kernel
theorem c3225tr_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225tr.values = true := by
  decide +kernel
theorem c3225t_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3225tl c3225tr (by decide +kernel) c3225tl_closed c3225tr_closed
noncomputable def c3225 : VerifiedNonhalting4 := ⟨c3225M,
  GhostNGram.check_neverHalts c3225M c3225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3225t_closed)⟩
noncomputable def c3226M : Machine 4 := unpackMachine4 239372477
noncomputable def c3226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030f3703200f80cc00c0cf030300f1
noncomputable def c3226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3226t⟩
theorem c3226t_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226t.values = true := by
  decide +kernel
noncomputable def c3226 : VerifiedNonhalting4 := ⟨c3226M,
  GhostNGram.check_neverHalts c3226M c3226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3226t_closed)⟩
noncomputable def c3227M : Machine 4 := unpackMachine4 303372477
noncomputable def c3227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003300c03ecf37032000c0f1c3c4c0c00c0cf003303cd
noncomputable def c3227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3227t⟩
theorem c3227t_closed : every (GhostNGram.checkLocal c3227M c3227S 1) c3227t.values = true := by
  decide +kernel
noncomputable def c3227 : VerifiedNonhalting4 := ⟨c3227M,
  GhostNGram.check_neverHalts c3227M c3227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3227t_closed)⟩
noncomputable def c3228M : Machine 4 := unpackMachine4 431372477
noncomputable def c3228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccc03c70cc30300cc3333cf000330f000c00f033c300c
noncomputable def c3228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e300f032ff3403200f83cdcf34ff10fc73f1ffc4fcd
noncomputable def c3228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3228tl c3228tr
noncomputable def c3228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3228t⟩
theorem c3228tl_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tl.values = true := by
  decide +kernel
theorem c3228tr_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tr.values = true := by
  decide +kernel
theorem c3228t_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3228tl c3228tr (by decide +kernel) c3228tl_closed c3228tr_closed
noncomputable def c3228 : VerifiedNonhalting4 := ⟨c3228M,
  GhostNGram.check_neverHalts c3228M c3228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3228t_closed)⟩
noncomputable def c3229M : Machine 4 := unpackMachine4 495372477
noncomputable def c3229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c3cdc0c803e03300f100c0cf0303000d
noncomputable def c3229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3229t⟩
theorem c3229t_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229t.values = true := by
  decide +kernel
noncomputable def c3229 : VerifiedNonhalting4 := ⟨c3229M,
  GhostNGram.check_neverHalts c3229M c3229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3229t_closed)⟩
noncomputable def c3230M : Machine 4 := unpackMachine4 559372477
noncomputable def c3230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030f3703200f80cc00c0cf030300f1
noncomputable def c3230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3230t⟩
theorem c3230t_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230t.values = true := by
  decide +kernel
noncomputable def c3230 : VerifiedNonhalting4 := ⟨c3230M,
  GhostNGram.check_neverHalts c3230M c3230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3230t_closed)⟩
noncomputable def c3231M : Machine 4 := unpackMachine4 751372477
noncomputable def c3231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f133300ccc333cccc030cf0f3c00f000c3c30c3c0c0c
noncomputable def c3231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33c0cbfcd00c803ecf37ccd0f37ff1cfc4ff13334fcd
noncomputable def c3231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3231tl c3231tr
noncomputable def c3231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3231t⟩
theorem c3231tl_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tl.values = true := by
  decide +kernel
theorem c3231tr_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tr.values = true := by
  decide +kernel
theorem c3231t_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3231tl c3231tr (by decide +kernel) c3231tl_closed c3231tr_closed
noncomputable def c3231 : VerifiedNonhalting4 := ⟨c3231M,
  GhostNGram.check_neverHalts c3231M c3231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3231t_closed)⟩
noncomputable def c3232M : Machine 4 := unpackMachine4 815372477
noncomputable def c3232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1f0c40f133300ccc333cccc030cf0f3c00f000c3c30c3c0c0c
noncomputable def c3232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33c0cbfcd00c803ecf37ccd0f37ff1cfc4ff13334fcd
noncomputable def c3232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3232tl c3232tr
noncomputable def c3232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3232t⟩
theorem c3232tl_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tl.values = true := by
  decide +kernel
theorem c3232tr_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tr.values = true := by
  decide +kernel
theorem c3232t_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3232tl c3232tr (by decide +kernel) c3232tl_closed c3232tr_closed
noncomputable def c3232 : VerifiedNonhalting4 := ⟨c3232M,
  GhostNGram.check_neverHalts c3232M c3232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3232t_closed)⟩
noncomputable def c3233M : Machine 4 := unpackMachine4 879372477
noncomputable def c3233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33f0cb3cdc0c803ec3c4ccc03c4c0c00c0cf003303cd
noncomputable def c3233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3233t⟩
theorem c3233t_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233t.values = true := by
  decide +kernel
noncomputable def c3233 : VerifiedNonhalting4 := ⟨c3233M,
  GhostNGram.check_neverHalts c3233M c3233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3233t_closed)⟩
noncomputable def c3234M : Machine 4 := unpackMachine4 943372477
noncomputable def c3234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03e30cffcdcf34fcdc0cb0f1c3300f1303003033c3cf003303cd
noncomputable def c3234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3234t⟩
theorem c3234t_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234t.values = true := by
  decide +kernel
noncomputable def c3234 : VerifiedNonhalting4 := ⟨c3234M,
  GhostNGram.check_neverHalts c3234M c3234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3234t_closed)⟩
noncomputable def c3235M : Machine 4 := unpackMachine4 1071372477
noncomputable def c3235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330f3703200f80cc00c0cf030300f1
noncomputable def c3235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3235t⟩
theorem c3235t_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235t.values = true := by
  decide +kernel
noncomputable def c3235 : VerifiedNonhalting4 := ⟨c3235M,
  GhostNGram.check_neverHalts c3235M c3235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3235t_closed)⟩
noncomputable def c3236M : Machine 4 := unpackMachine4 1135372477
noncomputable def c3236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c43f1f3330cc33300f13033cf000330f000c00f033c00cc
noncomputable def c3236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e30cf032ff3403200f83cdcf340cd3fc7ff1c334fcd
noncomputable def c3236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3236tl c3236tr
noncomputable def c3236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3236t⟩
theorem c3236tl_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236tl.values = true := by
  decide +kernel
theorem c3236tr_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236tr.values = true := by
  decide +kernel
theorem c3236t_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3236tl c3236tr (by decide +kernel) c3236tl_closed c3236tr_closed
noncomputable def c3236 : VerifiedNonhalting4 := ⟨c3236M,
  GhostNGram.check_neverHalts c3236M c3236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3236t_closed)⟩
noncomputable def c3237M : Machine 4 := unpackMachine4 575372477
noncomputable def c3237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3320f3703203c43cc3f303f10330c0c3c30cf000c00f03fc0ccc
noncomputable def c3237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3030c3fecff8cc303f833eccf803ec3cb3f2c0fb0fe
noncomputable def c3237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3237tl c3237tr
noncomputable def c3237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3237t⟩
theorem c3237tl_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237tl.values = true := by
  decide +kernel
theorem c3237tr_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237tr.values = true := by
  decide +kernel
theorem c3237t_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3237tl c3237tr (by decide +kernel) c3237tl_closed c3237tr_closed
noncomputable def c3237 : VerifiedNonhalting4 := ⟨c3237M,
  GhostNGram.check_neverHalts c3237M c3237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3237t_closed)⟩
noncomputable def c3238M : Machine 4 := unpackMachine4 639372477
noncomputable def c3238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c83cc03c43cd3030f0c00c0cf03fc00cc
noncomputable def c3238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0030c0c0c30cf80fec3cb3f200f83fe
noncomputable def c3238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3238tl c3238tr
noncomputable def c3238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3238t⟩
theorem c3238tl_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238tl.values = true := by
  decide +kernel
theorem c3238tr_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238tr.values = true := by
  decide +kernel
theorem c3238t_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3238tl c3238tr (by decide +kernel) c3238tl_closed c3238tr_closed
noncomputable def c3238 : VerifiedNonhalting4 := ⟨c3238M,
  GhostNGram.check_neverHalts c3238M c3238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3238t_closed)⟩
noncomputable def c3239M : Machine 4 := unpackMachine4 1215372477
noncomputable def c3239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10f343cc3f300f130300cc00c0cf00fc0ccc
noncomputable def c3239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcf3fe03cccf303fb0fe0fc803ec0f83fe
noncomputable def c3239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3239tl c3239tr
noncomputable def c3239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3239t⟩
theorem c3239tl_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tl.values = true := by
  decide +kernel
theorem c3239tr_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tr.values = true := by
  decide +kernel
theorem c3239t_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3239tl c3239tr (by decide +kernel) c3239tl_closed c3239tr_closed
noncomputable def c3239 : VerifiedNonhalting4 := ⟨c3239M,
  GhostNGram.check_neverHalts c3239M c3239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3239t_closed)⟩
noncomputable def c3240M : Machine 4 := unpackMachine4 1279372477
noncomputable def c3240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc0fec0c803e0ff83cc03c4c0c00c0cf003303cd
noncomputable def c3240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3240t⟩
theorem c3240t_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240t.values = true := by
  decide +kernel
noncomputable def c3240 : VerifiedNonhalting4 := ⟨c3240M,
  GhostNGram.check_neverHalts c3240M c3240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3240t_closed)⟩
noncomputable def c3241M : Machine 4 := unpackMachine4 2580477
noncomputable def c3241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c800d03343cd303003100c0c3033c00f1
noncomputable def c3241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3241t⟩
theorem c3241t_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241t.values = true := by
  decide +kernel
noncomputable def c3241 : VerifiedNonhalting4 := ⟨c3241M,
  GhostNGram.check_neverHalts c3241M c3241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3241t_closed)⟩
noncomputable def c3242M : Machine 4 := unpackMachine4 1295388477
noncomputable def c3242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f03203380f100c0cf030303cd
noncomputable def c3242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3242t⟩
theorem c3242t_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242t.values = true := by
  decide +kernel
noncomputable def c3242 : VerifiedNonhalting4 := ⟨c3242M,
  GhostNGram.check_neverHalts c3242M c3242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3242t_closed)⟩
noncomputable def c3243M : Machine 4 := unpackMachine4 7695388477
noncomputable def c3243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f03203380f100c0cf030303cd
noncomputable def c3243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3243t⟩
theorem c3243t_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243t.values = true := by
  decide +kernel
noncomputable def c3243 : VerifiedNonhalting4 := ⟨c3243M,
  GhostNGram.check_neverHalts c3243M c3243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3243t_closed)⟩
noncomputable def c3244M : Machine 4 := unpackMachine4 21775388477
noncomputable def c3244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff03203380f100c0cf030303cd
noncomputable def c3244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3244t⟩
theorem c3244t_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244t.values = true := by
  decide +kernel
noncomputable def c3244 : VerifiedNonhalting4 := ⟨c3244M,
  GhostNGram.check_neverHalts c3244M c3244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3244t_closed)⟩
noncomputable def c3245M : Machine 4 := unpackMachine4 23055388477
noncomputable def c3245tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf303ff00c03033f0000c030f000fc00ff0
noncomputable def c3245tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc800f2303c80fcd003c40ff100f34c032
noncomputable def c3245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c3245tll c3245tlr
noncomputable def c3245tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fff03ff03fff00ffc00fc00ff00ffccfce30f380fce303380ff233fc800ce00f38003f
noncomputable def c3245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c3245tl c3245tr
noncomputable def c3245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3245t⟩
theorem c3245tll_closed : every (GhostNGram.checkLocal c3245M c3245S 2) c3245tll.values = true := by
  decide +kernel
theorem c3245tlr_closed : every (GhostNGram.checkLocal c3245M c3245S 2) c3245tlr.values = true := by
  decide +kernel
theorem c3245tl_closed : every (GhostNGram.checkLocal c3245M c3245S 2) c3245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c3245tll c3245tlr (by decide +kernel) c3245tll_closed c3245tlr_closed
theorem c3245tr_closed : every (GhostNGram.checkLocal c3245M c3245S 2) c3245tr.values = true := by
  decide +kernel
theorem c3245t_closed : every (GhostNGram.checkLocal c3245M c3245S 2) c3245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c3245tl c3245tr (by decide +kernel) c3245tl_closed c3245tr_closed
noncomputable def c3245 : VerifiedNonhalting4 := ⟨c3245M,
  GhostNGram.check_neverHalts c3245M c3245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3245t_closed)⟩
noncomputable def c3246M : Machine 4 := unpackMachine4 543388477
noncomputable def c3246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c83f13f300f10f34c0c3c30cf000c00f03fc0ccc
noncomputable def c3246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0c0030f3b3ce300f30e033800ec3cb3f2c03b0ce
noncomputable def c3246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3246tl c3246tr
noncomputable def c3246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3246t⟩
theorem c3246tl_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tl.values = true := by
  decide +kernel
theorem c3246tr_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tr.values = true := by
  decide +kernel
theorem c3246t_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3246tl c3246tr (by decide +kernel) c3246tl_closed c3246tr_closed
noncomputable def c3246 : VerifiedNonhalting4 := ⟨c3246M,
  GhostNGram.check_neverHalts c3246M c3246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3246t_closed)⟩
noncomputable def c3247M : Machine 4 := unpackMachine4 607388477
noncomputable def c3247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3030f38003cfcb332c3c80ce0f34f0c03c4ff000c0cf03033032
noncomputable def c3247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3247t⟩
theorem c3247t_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247t.values = true := by
  decide +kernel
noncomputable def c3247 : VerifiedNonhalting4 := ⟨c3247M,
  GhostNGram.check_neverHalts c3247M c3247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3247t_closed)⟩
noncomputable def c3248M : Machine 4 := unpackMachine4 1183388477
noncomputable def c3248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf370323f300f10fc4c0c3c303f000c0cf03fc0ccc
noncomputable def c3248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf330f3b3ce30cf30e033b3f203cb0f2c03b0ce
noncomputable def c3248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3248tl c3248tr
noncomputable def c3248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3248t⟩
theorem c3248tl_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248tl.values = true := by
  decide +kernel
theorem c3248tr_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248tr.values = true := by
  decide +kernel
theorem c3248t_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3248tl c3248tr (by decide +kernel) c3248tl_closed c3248tr_closed
noncomputable def c3248 : VerifiedNonhalting4 := ⟨c3248M,
  GhostNGram.check_neverHalts c3248M c3248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3248t_closed)⟩
noncomputable def c3249M : Machine 4 := unpackMachine4 1247388477
noncomputable def c3249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303cc0cec3cb3f20f3b03203c43cd303003033c0ff03c33332
noncomputable def c3249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3249t⟩
theorem c3249t_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249t.values = true := by
  decide +kernel
noncomputable def c3249 : VerifiedNonhalting4 := ⟨c3249M,
  GhostNGram.check_neverHalts c3249M c3249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3249t_closed)⟩
noncomputable def c3250M : Machine 4 := unpackMachine4 1327388477
noncomputable def c3250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0300f1c3c7cf000c303033c0c0c
noncomputable def c3250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec3fbfcd0f373cd3f37032
noncomputable def c3250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3250tl c3250tr
noncomputable def c3250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3250t⟩
theorem c3250tl_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250tl.values = true := by
  decide +kernel
theorem c3250tr_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250tr.values = true := by
  decide +kernel
theorem c3250t_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3250tl c3250tr (by decide +kernel) c3250tl_closed c3250tr_closed
noncomputable def c3250 : VerifiedNonhalting4 := ⟨c3250M,
  GhostNGram.check_neverHalts c3250M c3250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3250t_closed)⟩
noncomputable def c3251M : Machine 4 := unpackMachine4 3887388477
noncomputable def c3251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03203f80f100c0cf030303cd
noncomputable def c3251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3251t⟩
theorem c3251t_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251t.values = true := by
  decide +kernel
noncomputable def c3251 : VerifiedNonhalting4 := ⟨c3251M,
  GhostNGram.check_neverHalts c3251M c3251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3251t_closed)⟩
noncomputable def c3252M : Machine 4 := unpackMachine4 23087388477
noncomputable def c3252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff03203f80f100c0cf030303cd
noncomputable def c3252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3252t⟩
theorem c3252t_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252t.values = true := by
  decide +kernel
noncomputable def c3252 : VerifiedNonhalting4 := ⟨c3252M,
  GhostNGram.check_neverHalts c3252M c3252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3252t_closed)⟩
noncomputable def c3253M : Machine 4 := unpackMachine4 575388477
noncomputable def c3253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320cc83f13f300f10f34c0c3c30cf000c00f03fc0ccc
noncomputable def c3253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0c0c30ffb3fe330f33e03fb03ec3cb3f20cfb0fe
noncomputable def c3253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3253tl c3253tr
noncomputable def c3253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3253t⟩
theorem c3253tl_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253tl.values = true := by
  decide +kernel
theorem c3253tr_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253tr.values = true := by
  decide +kernel
theorem c3253t_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3253tl c3253tr (by decide +kernel) c3253tl_closed c3253tr_closed
noncomputable def c3253 : VerifiedNonhalting4 := ⟨c3253M,
  GhostNGram.check_neverHalts c3253M c3253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3253t_closed)⟩
noncomputable def c3254M : Machine 4 := unpackMachine4 639388477
noncomputable def c3254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0030c0c0fec3cb3f20ffb03203c43cd303003033c0ff03c33332
noncomputable def c3254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3254t⟩
theorem c3254t_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254t.values = true := by
  decide +kernel
noncomputable def c3254 : VerifiedNonhalting4 := ⟨c3254M,
  GhostNGram.check_neverHalts c3254M c3254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3254t_closed)⟩
noncomputable def c3255M : Machine 4 := unpackMachine4 1215388477
noncomputable def c3255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3f300f10fc4c0c00c0cf00fc0ccc
noncomputable def c3255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff8cf30fcf0fe0fcb03e03f83fe
noncomputable def c3255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3255tl c3255tr
noncomputable def c3255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3255t⟩
theorem c3255tl_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tl.values = true := by
  decide +kernel
theorem c3255tr_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tr.values = true := by
  decide +kernel
theorem c3255t_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3255tl c3255tr (by decide +kernel) c3255tl_closed c3255tr_closed
noncomputable def c3255 : VerifiedNonhalting4 := ⟨c3255M,
  GhostNGram.check_neverHalts c3255M c3255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3255t_closed)⟩
noncomputable def c3256M : Machine 4 := unpackMachine4 1279388477
noncomputable def c3256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0c80fe0ff80f100c0cf030303cd
noncomputable def c3256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3256t⟩
theorem c3256t_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256t.values = true := by
  decide +kernel
noncomputable def c3256 : VerifiedNonhalting4 := ⟨c3256M,
  GhostNGram.check_neverHalts c3256M c3256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3256t_closed)⟩
noncomputable def c3257M : Machine 4 := unpackMachine4 1288996477
noncomputable def c3257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c43f100c4cccf3300f10030cf0f3c00f000c0c30c3c0c0c
noncomputable def c3257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc038032c0c800f3f343cdcf340cd3fc7ff1c337fcd
noncomputable def c3257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3257tl c3257tr
noncomputable def c3257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3257t⟩
theorem c3257tl_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257tl.values = true := by
  decide +kernel
theorem c3257tr_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257tr.values = true := by
  decide +kernel
theorem c3257t_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3257tl c3257tr (by decide +kernel) c3257tl_closed c3257tr_closed
noncomputable def c3257 : VerifiedNonhalting4 := ⟨c3257M,
  GhostNGram.check_neverHalts c3257M c3257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3257t_closed)⟩
noncomputable def c3258M : Machine 4 := unpackMachine4 1320996477
noncomputable def c3258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c43f130c4cccf3300f10030cf0f3c00f000c3c30c3c0c0c
noncomputable def c3258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc0f8032c0cb00f3f343cdcf34ccd3fc7ff1f337fcd
noncomputable def c3258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3258tl c3258tr
noncomputable def c3258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3258t⟩
theorem c3258tl_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258tl.values = true := by
  decide +kernel
theorem c3258tr_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258tr.values = true := by
  decide +kernel
theorem c3258t_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3258tl c3258tr (by decide +kernel) c3258tl_closed c3258tr_closed
noncomputable def c3258 : VerifiedNonhalting4 := ⟨c3258M,
  GhostNGram.check_neverHalts c3258M c3258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3258t_closed)⟩
noncomputable def c3259M : Machine 4 := unpackMachine4 2626596477
noncomputable def c3259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f37032000c0f100c0cf0303000d
noncomputable def c3259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3259t⟩
theorem c3259t_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259t.values = true := by
  decide +kernel
noncomputable def c3259 : VerifiedNonhalting4 := ⟨c3259M,
  GhostNGram.check_neverHalts c3259M c3259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3259t_closed)⟩
noncomputable def c3260M : Machine 4 := unpackMachine4 2690596477
noncomputable def c3260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033f03203343cd000c03103c4cf000c0c30303000d
noncomputable def c3260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3260t⟩
theorem c3260t_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260t.values = true := by
  decide +kernel
noncomputable def c3260 : VerifiedNonhalting4 := ⟨c3260M,
  GhostNGram.check_neverHalts c3260M c3260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3260t_closed)⟩
noncomputable def c3261M : Machine 4 := unpackMachine4 2818596477
noncomputable def c3261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f37032000c0f100c0cf0303000d
noncomputable def c3261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3261t⟩
theorem c3261t_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261t.values = true := by
  decide +kernel
noncomputable def c3261 : VerifiedNonhalting4 := ⟨c3261M,
  GhostNGram.check_neverHalts c3261M c3261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3261t_closed)⟩
noncomputable def c3262M : Machine 4 := unpackMachine4 2946596477
noncomputable def c3262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f37032000c0f100c0cf0303000d
noncomputable def c3262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3262t⟩
theorem c3262t_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262t.values = true := by
  decide +kernel
noncomputable def c3262 : VerifiedNonhalting4 := ⟨c3262M,
  GhostNGram.check_neverHalts c3262M c3262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3262t_closed)⟩
noncomputable def c3263M : Machine 4 := unpackMachine4 3010596477
noncomputable def c3263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033f03203343cd000c03103c4cf000c0c30303000d
noncomputable def c3263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3263t⟩
theorem c3263t_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263t.values = true := by
  decide +kernel
noncomputable def c3263 : VerifiedNonhalting4 := ⟨c3263M,
  GhostNGram.check_neverHalts c3263M c3263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3263t_closed)⟩
noncomputable def c3264M : Machine 4 := unpackMachine4 3138596477
noncomputable def c3264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f37032000c0f100c0cf0303000d
noncomputable def c3264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3264t⟩
theorem c3264t_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264t.values = true := by
  decide +kernel
noncomputable def c3264 : VerifiedNonhalting4 := ⟨c3264M,
  GhostNGram.check_neverHalts c3264M c3264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3264t_closed)⟩
noncomputable def c3265M : Machine 4 := unpackMachine4 3266596477
noncomputable def c3265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033f03203343cd00cc03103c4cf000c0c30303000d
noncomputable def c3265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3265t⟩
theorem c3265t_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265t.values = true := by
  decide +kernel
noncomputable def c3265 : VerifiedNonhalting4 := ⟨c3265M,
  GhostNGram.check_neverHalts c3265M c3265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3265t_closed)⟩
noncomputable def c3266M : Machine 4 := unpackMachine4 3330596477
noncomputable def c3266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34c3103c70f133c0c0c00c0c30f0c0031
noncomputable def c3266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00cc00fc03f3cdc334ccd0f37032
noncomputable def c3266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3266tl c3266tr
noncomputable def c3266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3266t⟩
theorem c3266tl_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266tl.values = true := by
  decide +kernel
theorem c3266tr_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266tr.values = true := by
  decide +kernel
theorem c3266t_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3266tl c3266tr (by decide +kernel) c3266tl_closed c3266tr_closed
noncomputable def c3266 : VerifiedNonhalting4 := ⟨c3266M,
  GhostNGram.check_neverHalts c3266M c3266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3266t_closed)⟩
noncomputable def c3267M : Machine 4 := unpackMachine4 3458596477
noncomputable def c3267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf370f10034c0c00c0cf0f3c00f1
noncomputable def c3267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fc33033c0333f37fcdc0c8c33
noncomputable def c3267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c3267tl c3267tr
noncomputable def c3267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3267t⟩
theorem c3267tl_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267tl.values = true := by
  decide +kernel
theorem c3267tr_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267tr.values = true := by
  decide +kernel
theorem c3267t_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c3267tl c3267tr (by decide +kernel) c3267tl_closed c3267tr_closed
noncomputable def c3267 : VerifiedNonhalting4 := ⟨c3267M,
  GhostNGram.check_neverHalts c3267M c3267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3267t_closed)⟩
noncomputable def c3268M : Machine 4 := unpackMachine4 3650596477
noncomputable def c3268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f3703200cc0f100c0cf0303000d
noncomputable def c3268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3268t⟩
theorem c3268t_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268t.values = true := by
  decide +kernel
noncomputable def c3268 : VerifiedNonhalting4 := ⟨c3268M,
  GhostNGram.check_neverHalts c3268M c3268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3268t_closed)⟩
noncomputable def c3269M : Machine 4 := unpackMachine4 3778596477
noncomputable def c3269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0f3c0c80330fcc0cd03c400d303003030c0cf000c43cd
noncomputable def c3269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3269t⟩
theorem c3269t_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269t.values = true := by
  decide +kernel
noncomputable def c3269 : VerifiedNonhalting4 := ⟨c3269M,
  GhostNGram.check_neverHalts c3269M c3269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3269t_closed)⟩
noncomputable def c3270M : Machine 4 := unpackMachine4 3848996477
noncomputable def c3270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f103c7ccc00c70f13030cf0f3c00f000c0c30c3c0ccc
noncomputable def c3270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc03b032003800fff373cd3f370cdffc40cd0f34032
noncomputable def c3270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3270tl c3270tr
noncomputable def c3270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3270t⟩
theorem c3270tl_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270tl.values = true := by
  decide +kernel
theorem c3270tr_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270tr.values = true := by
  decide +kernel
theorem c3270t_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3270tl c3270tr (by decide +kernel) c3270tl_closed c3270tr_closed
noncomputable def c3270 : VerifiedNonhalting4 := ⟨c3270M,
  GhostNGram.check_neverHalts c3270M c3270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3270t_closed)⟩
noncomputable def c3271M : Machine 4 := unpackMachine4 3880996477
noncomputable def c3271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f103c7ccc30c70f13030cf0f3c00f000c3c30c3c0ccc
noncomputable def c3271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc0fb03200fb00fff373cd3f37ccdffc4ccd0f34032
noncomputable def c3271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3271tl c3271tr
noncomputable def c3271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3271t⟩
theorem c3271tl_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tl.values = true := by
  decide +kernel
theorem c3271tr_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tr.values = true := by
  decide +kernel
theorem c3271t_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3271tl c3271tr (by decide +kernel) c3271tl_closed c3271tr_closed
noncomputable def c3271 : VerifiedNonhalting4 := ⟨c3271M,
  GhostNGram.check_neverHalts c3271M c3271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3271t_closed)⟩
noncomputable def c3272M : Machine 4 := unpackMachine4 5186596477
noncomputable def c3272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8003003c0f100c0cf030303cd
noncomputable def c3272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3272t⟩
theorem c3272t_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272t.values = true := by
  decide +kernel
noncomputable def c3272 : VerifiedNonhalting4 := ⟨c3272M,
  GhostNGram.check_neverHalts c3272M c3272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3272t_closed)⟩
noncomputable def c3273M : Machine 4 := unpackMachine4 5250596477
noncomputable def c3273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f37032000c03103c4cf000c0c3030300cd
noncomputable def c3273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3273t⟩
theorem c3273t_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273t.values = true := by
  decide +kernel
noncomputable def c3273 : VerifiedNonhalting4 := ⟨c3273M,
  GhostNGram.check_neverHalts c3273M c3273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3273t_closed)⟩
noncomputable def c3274M : Machine 4 := unpackMachine4 5378596477
noncomputable def c3274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8003003c0f100c0cf030303cd
noncomputable def c3274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3274t⟩
theorem c3274t_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274t.values = true := by
  decide +kernel
noncomputable def c3274 : VerifiedNonhalting4 := ⟨c3274M,
  GhostNGram.check_neverHalts c3274M c3274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3274t_closed)⟩
noncomputable def c3275M : Machine 4 := unpackMachine4 5506596477
noncomputable def c3275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8003003c0f100c0cf030303cd
noncomputable def c3275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3275t⟩
theorem c3275t_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275t.values = true := by
  decide +kernel
noncomputable def c3275 : VerifiedNonhalting4 := ⟨c3275M,
  GhostNGram.check_neverHalts c3275M c3275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3275t_closed)⟩
noncomputable def c3276M : Machine 4 := unpackMachine4 5570596477
noncomputable def c3276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f37032000c03103c4cf000c0c3030300cd
noncomputable def c3276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3276t⟩
theorem c3276t_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276t.values = true := by
  decide +kernel
noncomputable def c3276 : VerifiedNonhalting4 := ⟨c3276M,
  GhostNGram.check_neverHalts c3276M c3276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3276t_closed)⟩
noncomputable def c3277M : Machine 4 := unpackMachine4 5698596477
noncomputable def c3277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8003003c0f100c0cf030303cd
noncomputable def c3277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3277t⟩
theorem c3277t_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277t.values = true := by
  decide +kernel
noncomputable def c3277 : VerifiedNonhalting4 := ⟨c3277M,
  GhostNGram.check_neverHalts c3277M c3277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3277t_closed)⟩
noncomputable def c3278M : Machine 4 := unpackMachine4 5826596477
noncomputable def c3278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3cdc0c803330300f100c0c3033c00cd
noncomputable def c3278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3278t⟩
theorem c3278t_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278t.values = true := by
  decide +kernel
noncomputable def c3278 : VerifiedNonhalting4 := ⟨c3278M,
  GhostNGram.check_neverHalts c3278M c3278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3278t_closed)⟩
noncomputable def c3279M : Machine 4 := unpackMachine4 5890596477
noncomputable def c3279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf003f00fc0c83cdcf34033c3c4c3103c4cf000c3c303030ccd
noncomputable def c3279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3279t⟩
theorem c3279t_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279t.values = true := by
  decide +kernel
noncomputable def c3279 : VerifiedNonhalting4 := ⟨c3279M,
  GhostNGram.check_neverHalts c3279M c3279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3279t_closed)⟩
noncomputable def c3280M : Machine 4 := unpackMachine4 6018596477
noncomputable def c3280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf370f10f34c0c00c0cf0f3c00f1
noncomputable def c3280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033cc33ff3703200cfc33
noncomputable def c3280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3280tl c3280tr
noncomputable def c3280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3280t⟩
theorem c3280tl_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tl.values = true := by
  decide +kernel
theorem c3280tr_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tr.values = true := by
  decide +kernel
theorem c3280t_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3280tl c3280tr (by decide +kernel) c3280tl_closed c3280tr_closed
noncomputable def c3280 : VerifiedNonhalting4 := ⟨c3280M,
  GhostNGram.check_neverHalts c3280M c3280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3280t_closed)⟩
noncomputable def c3281M : Machine 4 := unpackMachine4 6210596477
noncomputable def c3281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8033003c0f100c0cf030303cd
noncomputable def c3281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3281t⟩
theorem c3281t_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281t.values = true := by
  decide +kernel
noncomputable def c3281 : VerifiedNonhalting4 := ⟨c3281M,
  GhostNGram.check_neverHalts c3281M c3281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3281t_closed)⟩
noncomputable def c3282M : Machine 4 := unpackMachine4 6338596477
noncomputable def c3282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf03cc3f3003c3cdc0c8c0c00c0cf003c4033
noncomputable def c3282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3282t⟩
theorem c3282t_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282t.values = true := by
  decide +kernel
noncomputable def c3282 : VerifiedNonhalting4 := ⟨c3282M,
  GhostNGram.check_neverHalts c3282M c3282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3282t_closed)⟩
noncomputable def c3283M : Machine 4 := unpackMachine4 7682596477
noncomputable def c3283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cfc3cb032cccb3f203c4c0c3c30cf000c03303fc03cd
noncomputable def c3283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3283t⟩
theorem c3283t_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283t.values = true := by
  decide +kernel
noncomputable def c3283 : VerifiedNonhalting4 := ⟨c3283M,
  GhostNGram.check_neverHalts c3283M c3283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3283t_closed)⟩
noncomputable def c3284M : Machine 4 := unpackMachine4 8962596477
noncomputable def c3284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3cdc0c833100c0cf030300f1
noncomputable def c3284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3284t⟩
theorem c3284t_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284t.values = true := by
  decide +kernel
noncomputable def c3284 : VerifiedNonhalting4 := ⟨c3284M,
  GhostNGram.check_neverHalts c3284M c3284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3284t_closed)⟩
noncomputable def c3285M : Machine 4 := unpackMachine4 10248996477
noncomputable def c3285tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x150754f36000280076a045b6001db400029d5340c000000006000001d53180000a000103116d8000a1c
noncomputable def c3285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaa9e5e840002a63281000003b6055ef79d534647bd0754f3600579d534642bde754d1900000003281
noncomputable def c3285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752723770584) c3285tll c3285tlr
noncomputable def c3285tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x45a0001d4ddef400eab4e0020001d4dc05400eab4e2a2c03aa709e8b00ea9c22bd003aad3adba00003827a2c03b61b405400003827a2c001f6a4af7aa797a17bdea9e5e84a8b0007da92a2c03b61b400000ea9c2
noncomputable def c3285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23532640161) c3285tl c3285tr
noncomputable def c3285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3aa603a80038000), (unpackWindows 11 3 5 0x8b6de8b15167bde57bc057bde82bd002a00028000), c3285t⟩
theorem c3285tll_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285tll.values = true := by
  decide +kernel
theorem c3285tlr_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285tlr.values = true := by
  decide +kernel
theorem c3285tl_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752723770584) c3285tll c3285tlr (by decide +kernel) c3285tll_closed c3285tlr_closed
theorem c3285tr_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285tr.values = true := by
  decide +kernel
theorem c3285t_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23532640161) c3285tl c3285tr (by decide +kernel) c3285tl_closed c3285tr_closed
noncomputable def c3285 : VerifiedNonhalting4 := ⟨c3285M,
  GhostNGram.check_neverHalts c3285M c3285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3285t_closed)⟩
noncomputable def c3286M : Machine 4 := unpackMachine4 10280996477
noncomputable def c3286tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4572001db22d5c800091c000a001da800029d5140c000000006000001d51180000a000103115c800091c
noncomputable def c3286tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a2a001f2a40002a23281000003b5c56d6b1d51b5401507546d50a8b1d51b5445ac7546d500000003281
noncomputable def c3286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3117206763208) c3286tll c3286tlr
noncomputable def c3286trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a2a03aa2eab990000382000003aa2ead6a80ed765b5aa001f2a4a8a80ed76545aa03b5d940540000382
noncomputable def c3286trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb55c001d4dc0070007537455c001d4dd16b00eaac6b5aa03aa2e805400eaac62a2c03aab1ad6b00eaac6
noncomputable def c3286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196820441274) c3286trl c3286trr
noncomputable def c3286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196819512489) c3286tl c3286tr
noncomputable def c3286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3aa203a80038000), (unpackWindows 11 3 5 0x16ae515cdad645ac545ad6aa2d52a2a02a00028000), c3286t⟩
theorem c3286tll_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tll.values = true := by
  decide +kernel
theorem c3286tlr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tlr.values = true := by
  decide +kernel
theorem c3286tl_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3117206763208) c3286tll c3286tlr (by decide +kernel) c3286tll_closed c3286tlr_closed
theorem c3286trl_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286trl.values = true := by
  decide +kernel
theorem c3286trr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286trr.values = true := by
  decide +kernel
theorem c3286tr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196820441274) c3286trl c3286trr (by decide +kernel) c3286trl_closed c3286trr_closed
theorem c3286t_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196819512489) c3286tl c3286tr (by decide +kernel) c3286tl_closed c3286tr_closed
noncomputable def c3286 : VerifiedNonhalting4 := ⟨c3286M,
  GhostNGram.check_neverHalts c3286M c3286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3286t_closed)⟩
noncomputable def c3287M : Machine 4 := unpackMachine4 11650596477
noncomputable def c3287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f0320c0c0f100c0cf030303cd
noncomputable def c3287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3287t⟩
theorem c3287t_closed : every (GhostNGram.checkLocal c3287M c3287S 1) c3287t.values = true := by
  decide +kernel
noncomputable def c3287 : VerifiedNonhalting4 := ⟨c3287M,
  GhostNGram.check_neverHalts c3287M c3287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3287t_closed)⟩
noncomputable def c3288M : Machine 4 := unpackMachine4 11778596477
noncomputable def c3288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0030c0c0c303c43cd00c0cf03033032
noncomputable def c3288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3288t⟩
theorem c3288t_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288t.values = true := by
  decide +kernel
noncomputable def c3288 : VerifiedNonhalting4 := ⟨c3288M,
  GhostNGram.check_neverHalts c3288M c3288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3288t_closed)⟩
noncomputable def c3289M : Machine 4 := unpackMachine4 11906596477
noncomputable def c3289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cfcfcb332c3c83030f34f0c03c4ff000c0cf03033032
noncomputable def c3289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3289t⟩
theorem c3289t_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289t.values = true := by
  decide +kernel
noncomputable def c3289 : VerifiedNonhalting4 := ⟨c3289M,
  GhostNGram.check_neverHalts c3289M c3289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3289t_closed)⟩
noncomputable def c3290M : Machine 4 := unpackMachine4 11970596477
noncomputable def c3290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334f0c00c40f133c0ff000c0c303cc0c0c
noncomputable def c3290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cfcfc8003c0cb332c3c8303
noncomputable def c3290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3290tl c3290tr
noncomputable def c3290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3290t⟩
theorem c3290tl_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290tl.values = true := by
  decide +kernel
theorem c3290tr_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290tr.values = true := by
  decide +kernel
theorem c3290t_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3290tl c3290tr (by decide +kernel) c3290tl_closed c3290tr_closed
noncomputable def c3290 : VerifiedNonhalting4 := ⟨c3290M,
  GhostNGram.check_neverHalts c3290M c3290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3290t_closed)⟩
noncomputable def c3291M : Machine 4 := unpackMachine4 12098596477
noncomputable def c3291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0c0c0cfcfcb332c3c80030f34f0c03c4ff000c0cf03033032
noncomputable def c3291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3291t⟩
theorem c3291t_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291t.values = true := by
  decide +kernel
noncomputable def c3291 : VerifiedNonhalting4 := ⟨c3291M,
  GhostNGram.check_neverHalts c3291M c3291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3291t_closed)⟩
noncomputable def c3292M : Machine 4 := unpackMachine4 12226596477
noncomputable def c3292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f0320ccc0f100c0cf030303cd
noncomputable def c3292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3292t⟩
theorem c3292t_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292t.values = true := by
  decide +kernel
noncomputable def c3292 : VerifiedNonhalting4 := ⟨c3292M,
  GhostNGram.check_neverHalts c3292M c3292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3292t_closed)⟩
noncomputable def c3293M : Machine 4 := unpackMachine4 12290596477
noncomputable def c3293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4c0c00c0cf0f3c3c0c
noncomputable def c3293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ff33033c3333f37fcdc0c8f33
noncomputable def c3293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3293tl c3293tr
noncomputable def c3293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3293t⟩
theorem c3293tl_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293tl.values = true := by
  decide +kernel
theorem c3293tr_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293tr.values = true := by
  decide +kernel
theorem c3293t_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3293tl c3293tr (by decide +kernel) c3293tl_closed c3293tr_closed
noncomputable def c3293 : VerifiedNonhalting4 := ⟨c3293M,
  GhostNGram.check_neverHalts c3293M c3293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3293t_closed)⟩
noncomputable def c3294M : Machine 4 := unpackMachine4 12418596477
noncomputable def c3294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330ccfcdff3703230300f100c0cf0f3c03cd
noncomputable def c3294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc0ff03c0cf33cfcf30cccf33fccc00f
noncomputable def c3294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3294tl c3294tr
noncomputable def c3294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3294t⟩
theorem c3294tl_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294tl.values = true := by
  decide +kernel
theorem c3294tr_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294tr.values = true := by
  decide +kernel
theorem c3294t_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3294tl c3294tr (by decide +kernel) c3294tl_closed c3294tr_closed
noncomputable def c3294 : VerifiedNonhalting4 := ⟨c3294M,
  GhostNGram.check_neverHalts c3294M c3294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3294t_closed)⟩
noncomputable def c3295M : Machine 4 := unpackMachine4 12610596477
noncomputable def c3295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cfcfcb332c3c83330f34f0c03c4ff000c0cf03033032
noncomputable def c3295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3295t⟩
theorem c3295t_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295t.values = true := by
  decide +kernel
noncomputable def c3295 : VerifiedNonhalting4 := ⟨c3295M,
  GhostNGram.check_neverHalts c3295M c3295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3295t_closed)⟩
noncomputable def c3296M : Machine 4 := unpackMachine4 12738596477
noncomputable def c3296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3f3033c333c3cb3f203cf03203c43cd303003033c0ff03c33332
noncomputable def c3296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3296t⟩
theorem c3296t_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296t.values = true := by
  decide +kernel
noncomputable def c3296 : VerifiedNonhalting4 := ⟨c3296M,
  GhostNGram.check_neverHalts c3296M c3296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3296t_closed)⟩
noncomputable def c3297M : Machine 4 := unpackMachine4 14082596477
noncomputable def c3297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f37032303003033c00f1
noncomputable def c3297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3297t⟩
theorem c3297t_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297t.values = true := by
  decide +kernel
noncomputable def c3297 : VerifiedNonhalting4 := ⟨c3297M,
  GhostNGram.check_neverHalts c3297M c3297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3297t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
