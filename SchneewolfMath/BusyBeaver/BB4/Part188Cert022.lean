import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c3155M : Machine 4 := unpackMachine4 18368695297
noncomputable def c3155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0fff00c003300c03f030800d303403100c000c03c43c2
noncomputable def c3155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3155t⟩
theorem c3155t_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155t.values = true := by
  decide +kernel
noncomputable def c3155 : VerifiedNonhalting4 := ⟨c3155M,
  GhostNGram.check_neverHalts c3155M c3155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3155t_closed)⟩
noncomputable def c3156M : Machine 4 := unpackMachine4 18368695337
noncomputable def c3156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc0d00c000c03c43c2
noncomputable def c3156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3156t⟩
theorem c3156t_closed : every (GhostNGram.checkLocal c3156M c3156S 1) c3156t.values = true := by
  decide +kernel
noncomputable def c3156 : VerifiedNonhalting4 := ⟨c3156M,
  GhostNGram.check_neverHalts c3156M c3156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3156t_closed)⟩
noncomputable def c3157M : Machine 4 := unpackMachine4 18368695357
noncomputable def c3157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffc030f08c0300fc00d303403100c000c03c40c2
noncomputable def c3157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3157t⟩
theorem c3157t_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157t.values = true := by
  decide +kernel
noncomputable def c3157 : VerifiedNonhalting4 := ⟨c3157M,
  GhostNGram.check_neverHalts c3157M c3157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3157t_closed)⟩
noncomputable def c3158M : Machine 4 := unpackMachine4 18368695377
noncomputable def c3158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fcc3f300c3c2000fc03000800d303403100c000c03c40c2
noncomputable def c3158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3158t⟩
theorem c3158t_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158t.values = true := by
  decide +kernel
noncomputable def c3158 : VerifiedNonhalting4 := ⟨c3158M,
  GhostNGram.check_neverHalts c3158M c3158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3158t_closed)⟩
noncomputable def c3159M : Machine 4 := unpackMachine4 18368695397
noncomputable def c3159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0fff00c003300c03f030800d303403100c000c03c43c2
noncomputable def c3159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3159t⟩
theorem c3159t_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159t.values = true := by
  decide +kernel
noncomputable def c3159 : VerifiedNonhalting4 := ⟨c3159M,
  GhostNGram.check_neverHalts c3159M c3159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3159t_closed)⟩
noncomputable def c3160M : Machine 4 := unpackMachine4 18368695437
noncomputable def c3160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfff030f0bc03f30cf0d03c4c0d3cc003030c033000f00cd
noncomputable def c3160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3160t⟩
theorem c3160t_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160t.values = true := by
  decide +kernel
noncomputable def c3160 : VerifiedNonhalting4 := ⟨c3160M,
  GhostNGram.check_neverHalts c3160M c3160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3160t_closed)⟩
noncomputable def c3161M : Machine 4 := unpackMachine4 18368695497
noncomputable def c3161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc03f00cc3f0034c0d00c003c03c43c2
noncomputable def c3161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3161t⟩
theorem c3161t_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161t.values = true := by
  decide +kernel
noncomputable def c3161 : VerifiedNonhalting4 := ⟨c3161M,
  GhostNGram.check_neverHalts c3161M c3161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3161t_closed)⟩
noncomputable def c3162M : Machine 4 := unpackMachine4 18368695537
noncomputable def c3162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c43fc33f3cfc3ff0c3cf0f03f000c00f000f00fc
noncomputable def c3162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3c23037c0df00c0ff
noncomputable def c3162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3162tl c3162tr
noncomputable def c3162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3162t⟩
theorem c3162tl_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tl.values = true := by
  decide +kernel
theorem c3162tr_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tr.values = true := by
  decide +kernel
theorem c3162t_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3162tl c3162tr (by decide +kernel) c3162tl_closed c3162tr_closed
noncomputable def c3162 : VerifiedNonhalting4 := ⟨c3162M,
  GhostNGram.check_neverHalts c3162M c3162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3162t_closed)⟩
noncomputable def c3163M : Machine 4 := unpackMachine4 18368695557
noncomputable def c3163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc0d00c003c03c43c2
noncomputable def c3163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3163t⟩
theorem c3163t_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163t.values = true := by
  decide +kernel
noncomputable def c3163 : VerifiedNonhalting4 := ⟨c3163M,
  GhostNGram.check_neverHalts c3163M c3163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3163t_closed)⟩
noncomputable def c3164M : Machine 4 := unpackMachine4 18368695577
noncomputable def c3164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff300fc0300fcc0d03080f100c003c00343c2
noncomputable def c3164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3164t⟩
theorem c3164t_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164t.values = true := by
  decide +kernel
noncomputable def c3164 : VerifiedNonhalting4 := ⟨c3164M,
  GhostNGram.check_neverHalts c3164M c3164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3164t_closed)⟩
noncomputable def c3165M : Machine 4 := unpackMachine4 18368695597
noncomputable def c3165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2300c30d3c340c203c400d00c003c0cc4c0d
noncomputable def c3165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3f0cfcf3f330fcc33c0ff03030c03f
noncomputable def c3165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c3165tl c3165tr
noncomputable def c3165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3165t⟩
theorem c3165tl_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165tl.values = true := by
  decide +kernel
theorem c3165tr_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165tr.values = true := by
  decide +kernel
theorem c3165t_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c3165tl c3165tr (by decide +kernel) c3165tl_closed c3165tr_closed
noncomputable def c3165 : VerifiedNonhalting4 := ⟨c3165M,
  GhostNGram.check_neverHalts c3165M c3165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3165t_closed)⟩
noncomputable def c3166M : Machine 4 := unpackMachine4 18368703217
noncomputable def c3166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff300fc0300fcc0d03080f100c003100343c2
noncomputable def c3166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3166t⟩
theorem c3166t_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166t.values = true := by
  decide +kernel
noncomputable def c3166 : VerifiedNonhalting4 := ⟨c3166M,
  GhostNGram.check_neverHalts c3166M c3166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3166t_closed)⟩
noncomputable def c3167M : Machine 4 := unpackMachine4 18371911217
noncomputable def c3167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc3c200c00f1303400e
noncomputable def c3167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3167t⟩
theorem c3167t_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167t.values = true := by
  decide +kernel
noncomputable def c3167 : VerifiedNonhalting4 := ⟨c3167M,
  GhostNGram.check_neverHalts c3167M c3167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3167t_closed)⟩
noncomputable def c3168M : Machine 4 := unpackMachine4 18387911217
noncomputable def c3168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc3c200c00f1303400e
noncomputable def c3168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3168t⟩
theorem c3168t_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168t.values = true := by
  decide +kernel
noncomputable def c3168 : VerifiedNonhalting4 := ⟨c3168M,
  GhostNGram.check_neverHalts c3168M c3168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3168t_closed)⟩
noncomputable def c3169M : Machine 4 := unpackMachine4 18403911217
noncomputable def c3169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c20c080c2033430d3c34002003433103c4f3000c0c3000c4c0d
noncomputable def c3169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff30ffcc300fc33f030cf03fc0fc03000cc030c0ccc3
noncomputable def c3169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3169tl c3169tr
noncomputable def c3169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3169t⟩
theorem c3169tl_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169tl.values = true := by
  decide +kernel
theorem c3169tr_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169tr.values = true := by
  decide +kernel
theorem c3169t_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3169tl c3169tr (by decide +kernel) c3169tl_closed c3169tr_closed
noncomputable def c3169 : VerifiedNonhalting4 := ⟨c3169M,
  GhostNGram.check_neverHalts c3169M c3169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3169t_closed)⟩
noncomputable def c3170M : Machine 4 := unpackMachine4 18368719217
noncomputable def c3170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffc03000cc0300fcc0d03080f100c003100343c2
noncomputable def c3170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3170t⟩
theorem c3170t_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170t.values = true := by
  decide +kernel
noncomputable def c3170 : VerifiedNonhalting4 := ⟨c3170M,
  GhostNGram.check_neverHalts c3170M c3170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3170t_closed)⟩
noncomputable def c3171M : Machine 4 := unpackMachine4 18368735277
noncomputable def c3171tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c4c0c00c0c30f0c3c0c
noncomputable def c3171tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f7c3d00f703d30f40fd
noncomputable def c3171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3171tll c3171tlr
noncomputable def c3171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03fc03f300fc03c0fffc2cf08fc2f3080c2c308cc20f08003
noncomputable def c3171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c3171tl c3171tr
noncomputable def c3171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3171t⟩
theorem c3171tll_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tll.values = true := by
  decide +kernel
theorem c3171tlr_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tlr.values = true := by
  decide +kernel
theorem c3171tl_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3171tll c3171tlr (by decide +kernel) c3171tll_closed c3171tlr_closed
theorem c3171tr_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tr.values = true := by
  decide +kernel
theorem c3171t_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c3171tl c3171tr (by decide +kernel) c3171tl_closed c3171tr_closed
noncomputable def c3171 : VerifiedNonhalting4 := ⟨c3171M,
  GhostNGram.check_neverHalts c3171M c3171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3171t_closed)⟩
noncomputable def c3172M : Machine 4 := unpackMachine4 18368735337
noncomputable def c3172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff33f43c2f00fc0c03c400c00c3c303030c3d
noncomputable def c3172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3172t⟩
theorem c3172t_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172t.values = true := by
  decide +kernel
noncomputable def c3172 : VerifiedNonhalting4 := ⟨c3172M,
  GhostNGram.check_neverHalts c3172M c3172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3172t_closed)⟩
noncomputable def c3173M : Machine 4 := unpackMachine4 18368735537
noncomputable def c3173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c3d3ff3ffc03c4cfcf3f03f000c3c30f0f03fc
noncomputable def c3173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3c233f7cfdf00c0ff
noncomputable def c3173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3173tl c3173tr
noncomputable def c3173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3173t⟩
theorem c3173tl_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173tl.values = true := by
  decide +kernel
theorem c3173tr_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173tr.values = true := by
  decide +kernel
theorem c3173t_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3173tl c3173tr (by decide +kernel) c3173tl_closed c3173tr_closed
noncomputable def c3173 : VerifiedNonhalting4 := ⟨c3173M,
  GhostNGram.check_neverHalts c3173M c3173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3173t_closed)⟩
noncomputable def c3174M : Machine 4 := unpackMachine4 18368775237
noncomputable def c3174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0bc0330fc0f100c000c0330c3d
noncomputable def c3174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3174t⟩
theorem c3174t_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174t.values = true := by
  decide +kernel
noncomputable def c3174 : VerifiedNonhalting4 := ⟨c3174M,
  GhostNGram.check_neverHalts c3174M c3174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3174t_closed)⟩
noncomputable def c3175M : Machine 4 := unpackMachine4 18368775257
noncomputable def c3175tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330ff0ffc3cf000c00f033c03f0
noncomputable def c3175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f43f100f7fccf3303cc3f300f1
noncomputable def c3175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3175tll c3175tlr
noncomputable def c3175trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08ffdfff43fdf0f40fdc3f73fd
noncomputable def c3175trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c3175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c3175trl c3175trr
noncomputable def c3175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3175tl c3175tr
noncomputable def c3175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3175t⟩
theorem c3175tll_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175tll.values = true := by
  decide +kernel
theorem c3175tlr_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175tlr.values = true := by
  decide +kernel
theorem c3175tl_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3175tll c3175tlr (by decide +kernel) c3175tll_closed c3175tlr_closed
theorem c3175trl_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175trl.values = true := by
  decide +kernel
theorem c3175trr_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175trr.values = true := by
  decide +kernel
theorem c3175tr_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c3175trl c3175trr (by decide +kernel) c3175trl_closed c3175trr_closed
theorem c3175t_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3175tl c3175tr (by decide +kernel) c3175tl_closed c3175tr_closed
noncomputable def c3175 : VerifiedNonhalting4 := ⟨c3175M,
  GhostNGram.check_neverHalts c3175M c3175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3175t_closed)⟩
noncomputable def c3176M : Machine 4 := unpackMachine4 18368775297
noncomputable def c3176tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22b882dbc2c7e220b6f0b2388edbbc2c019e0b6f0b1eb882dbc2c7ae3b6ef0b22b8edbbc2c000000006000006dbb998019fb6ef0b1f88edbbc2c
noncomputable def c3176tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22b882db6e07e220b6db8000302db6e0019e0b6db81eb882db6e08ae3b6edb81f88edbb6e0000c046f0f0067edbb6e07ae3b6edb82388edbb6e0
noncomputable def c3176tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2441826122796) c3176tlll c3176tllr
noncomputable def c3176tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcfc376ddc55c70ddb7714cf5b76ddc55c56ddb7717115b76ddc5019e00236b4003376ddbd0000000ca04000377328100016db6a640035b6ddbd
noncomputable def c3176tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1b0005b714cf58016dc55c56005b7171158016dc533f16db771571c5b6ddc533d76db7715715db6ddc5c4576db771711c5b6ddc5
noncomputable def c3176tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3374828674501) c3176tlrl c3176tlrr
noncomputable def c3176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2441826121440) c3176tll c3176tlr
noncomputable def c3176trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd888000b23019fb6ed6dc067800058f000c000de5c00337737970001b994c080006db53025c70005b71711c0016dc500000194c08cf58000403
noncomputable def c3176trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3376d7d7000d6db5f5df8882db5b78e220b6d6dc067edbb5cf019e0b6d6ddeb882db5b78ae3b6ed6ddf88edbb5b78e23b6ed6de2b882db5b7
noncomputable def c3176trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2111225705911) c3176trll c3176trlr
noncomputable def c3176trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x311c376d8ef33d76db63bf115b76d8ef33f0ddb63bd71c376d8ef01b000223bccf5b76d8ef8ae20002d6df888000b5b8e220002d6d715b76d8ef
noncomputable def c3176trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc470005a3bf11580168ef33f0005a3bd71c00168efc4716db63bccf580168efc4576db63bccfc5b6d8ef5c716db63bd71580168ef
noncomputable def c3176trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586415196399) c3176trrl c3176trrr
noncomputable def c3176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2111110646619) c3176trl c3176trr
noncomputable def c3176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 892279549381) c3176tl c3176tr
noncomputable def c3176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2dbdb760059bb9db6d6eda00200018000), (unpackWindows 14 3 5 0x311c2e3833f00362388bf118ae2f5c4067e22b5c5667ac0030000), c3176t⟩
theorem c3176tlll_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176tlll.values = true := by
  decide +kernel
theorem c3176tllr_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176tllr.values = true := by
  decide +kernel
theorem c3176tll_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2441826122796) c3176tlll c3176tllr (by decide +kernel) c3176tlll_closed c3176tllr_closed
theorem c3176tlrl_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176tlrl.values = true := by
  decide +kernel
theorem c3176tlrr_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176tlrr.values = true := by
  decide +kernel
theorem c3176tlr_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3374828674501) c3176tlrl c3176tlrr (by decide +kernel) c3176tlrl_closed c3176tlrr_closed
theorem c3176tl_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2441826121440) c3176tll c3176tlr (by decide +kernel) c3176tll_closed c3176tlr_closed
theorem c3176trll_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176trll.values = true := by
  decide +kernel
theorem c3176trlr_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176trlr.values = true := by
  decide +kernel
theorem c3176trl_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2111225705911) c3176trll c3176trlr (by decide +kernel) c3176trll_closed c3176trlr_closed
theorem c3176trrl_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176trrl.values = true := by
  decide +kernel
theorem c3176trrr_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176trrr.values = true := by
  decide +kernel
theorem c3176trr_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586415196399) c3176trrl c3176trrr (by decide +kernel) c3176trrl_closed c3176trrr_closed
theorem c3176tr_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2111110646619) c3176trl c3176trr (by decide +kernel) c3176trl_closed c3176trr_closed
theorem c3176t_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 892279549381) c3176tl c3176tr (by decide +kernel) c3176tl_closed c3176tr_closed
noncomputable def c3176 : VerifiedNonhalting4 := ⟨c3176M,
  GhostNGram.check_neverHalts c3176M c3176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3176t_closed)⟩
noncomputable def c3177M : Machine 4 := unpackMachine4 18368775337
noncomputable def c3177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03ffcc3f00ff0330fcc3d3cf40cc00c033003c43c2
noncomputable def c3177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3177t⟩
theorem c3177t_closed : every (GhostNGram.checkLocal c3177M c3177S 1) c3177t.values = true := by
  decide +kernel
noncomputable def c3177 : VerifiedNonhalting4 := ⟨c3177M,
  GhostNGram.check_neverHalts c3177M c3177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3177t_closed)⟩
noncomputable def c3178M : Machine 4 := unpackMachine4 18368775357
noncomputable def c3178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0cc40f10fc4ccc00c00f00333ccc
noncomputable def c3178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c3c2300ff3df0f433d3cf40c2
noncomputable def c3178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3178tll c3178tlr
noncomputable def c3178trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcfc3fc0ccc3f30ffc3
noncomputable def c3178trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c3178trl c3178trr
noncomputable def c3178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c3178tl c3178tr
noncomputable def c3178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3178t⟩
theorem c3178tll_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tll.values = true := by
  decide +kernel
theorem c3178tlr_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tlr.values = true := by
  decide +kernel
theorem c3178tl_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3178tll c3178tlr (by decide +kernel) c3178tll_closed c3178tlr_closed
theorem c3178trl_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178trl.values = true := by
  decide +kernel
theorem c3178trr_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178trr.values = true := by
  decide +kernel
theorem c3178tr_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c3178trl c3178trr (by decide +kernel) c3178trl_closed c3178trr_closed
theorem c3178t_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c3178tl c3178tr (by decide +kernel) c3178tl_closed c3178tr_closed
noncomputable def c3178 : VerifiedNonhalting4 := ⟨c3178M,
  GhostNGram.check_neverHalts c3178M c3178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3178t_closed)⟩
noncomputable def c3179M : Machine 4 := unpackMachine4 18368775397
noncomputable def c3179tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00c40f10fc4ccc00c00f00333ccc
noncomputable def c3179tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c3c2300ff3df0f433d3cf40c2
noncomputable def c3179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3179tll c3179tlr
noncomputable def c3179trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fff0c03f30ffcc33c0ff03330cfc3
noncomputable def c3179trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c3179trl c3179trr
noncomputable def c3179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c3179tl c3179tr
noncomputable def c3179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3179t⟩
theorem c3179tll_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179tll.values = true := by
  decide +kernel
theorem c3179tlr_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179tlr.values = true := by
  decide +kernel
theorem c3179tl_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3179tll c3179tlr (by decide +kernel) c3179tll_closed c3179tlr_closed
theorem c3179trl_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179trl.values = true := by
  decide +kernel
theorem c3179trr_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179trr.values = true := by
  decide +kernel
theorem c3179tr_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c3179trl c3179trr (by decide +kernel) c3179trl_closed c3179trr_closed
theorem c3179t_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c3179tl c3179tr (by decide +kernel) c3179tl_closed c3179tr_closed
noncomputable def c3179 : VerifiedNonhalting4 := ⟨c3179M,
  GhostNGram.check_neverHalts c3179M c3179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3179t_closed)⟩
noncomputable def c3180M : Machine 4 := unpackMachine4 18368775437
noncomputable def c3180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c3180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0bc0330fccfd03c4c3df0f7cfd
noncomputable def c3180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3180tl c3180tr
noncomputable def c3180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3180t⟩
theorem c3180tl_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180tl.values = true := by
  decide +kernel
theorem c3180tr_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180tr.values = true := by
  decide +kernel
theorem c3180t_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3180tl c3180tr (by decide +kernel) c3180tl_closed c3180tr_closed
noncomputable def c3180 : VerifiedNonhalting4 := ⟨c3180M,
  GhostNGram.check_neverHalts c3180M c3180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3180t_closed)⟩
noncomputable def c3181M : Machine 4 := unpackMachine4 18368775457
noncomputable def c3181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d00c00fc03c43c2
noncomputable def c3181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3181t⟩
theorem c3181t_closed : every (GhostNGram.checkLocal c3181M c3181S 1) c3181t.values = true := by
  decide +kernel
noncomputable def c3181 : VerifiedNonhalting4 := ⟨c3181M,
  GhostNGram.check_neverHalts c3181M c3181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3181t_closed)⟩
noncomputable def c3182M : Machine 4 := unpackMachine4 18368775497
noncomputable def c3182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d00c00fc03c43c2
noncomputable def c3182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3182t⟩
theorem c3182t_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182t.values = true := by
  decide +kernel
noncomputable def c3182 : VerifiedNonhalting4 := ⟨c3182M,
  GhostNGram.check_neverHalts c3182M c3182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3182t_closed)⟩
noncomputable def c3183M : Machine 4 := unpackMachine4 18368775537
noncomputable def c3183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130f4ffcfff00f133f3cfc00c03f003f03fc
noncomputable def c3183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0f0bc0330fccff
noncomputable def c3183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3183tl c3183tr
noncomputable def c3183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3183t⟩
theorem c3183tl_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183tl.values = true := by
  decide +kernel
theorem c3183tr_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183tr.values = true := by
  decide +kernel
theorem c3183t_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3183tl c3183tr (by decide +kernel) c3183tl_closed c3183tr_closed
noncomputable def c3183 : VerifiedNonhalting4 := ⟨c3183M,
  GhostNGram.check_neverHalts c3183M c3183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3183t_closed)⟩
noncomputable def c3184M : Machine 4 := unpackMachine4 18368775557
noncomputable def c3184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff00f10fc7cfc0ff00fc00c03f033f0ffc
noncomputable def c3184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3c23ff7ffdf00c0ff
noncomputable def c3184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3184tl c3184tr
noncomputable def c3184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3184t⟩
theorem c3184tl_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184tl.values = true := by
  decide +kernel
theorem c3184tr_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184tr.values = true := by
  decide +kernel
theorem c3184t_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3184tl c3184tr (by decide +kernel) c3184tl_closed c3184tr_closed
noncomputable def c3184 : VerifiedNonhalting4 := ⟨c3184M,
  GhostNGram.check_neverHalts c3184M c3184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3184t_closed)⟩
noncomputable def c3185M : Machine 4 := unpackMachine4 18368775577
noncomputable def c3185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d00c00fc03c43c2
noncomputable def c3185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3185t⟩
theorem c3185t_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185t.values = true := by
  decide +kernel
noncomputable def c3185 : VerifiedNonhalting4 := ⟨c3185M,
  GhostNGram.check_neverHalts c3185M c3185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3185t_closed)⟩
noncomputable def c3186M : Machine 4 := unpackMachine4 18368775597
noncomputable def c3186tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0cc40f10fc4cfc00c00f003f3cfc
noncomputable def c3186tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c3c2300ff3df0f433d3cf40c2
noncomputable def c3186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3186tll c3186tlr
noncomputable def c3186trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fff0c03f30fc3c3fc0ccc3f30cfc3
noncomputable def c3186trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c3186trl c3186trr
noncomputable def c3186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c3186tl c3186tr
noncomputable def c3186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3186t⟩
theorem c3186tll_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186tll.values = true := by
  decide +kernel
theorem c3186tlr_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186tlr.values = true := by
  decide +kernel
theorem c3186tl_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3186tll c3186tlr (by decide +kernel) c3186tll_closed c3186tlr_closed
theorem c3186trl_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186trl.values = true := by
  decide +kernel
theorem c3186trr_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186trr.values = true := by
  decide +kernel
theorem c3186tr_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c3186trl c3186trr (by decide +kernel) c3186trl_closed c3186trr_closed
theorem c3186t_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c3186tl c3186tr (by decide +kernel) c3186tl_closed c3186tr_closed
noncomputable def c3186 : VerifiedNonhalting4 := ⟨c3186M,
  GhostNGram.check_neverHalts c3186M c3186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3186t_closed)⟩
noncomputable def c3187M : Machine 4 := unpackMachine4 18368783217
noncomputable def c3187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd30f7c3d00c00f10fc40fd
noncomputable def c3187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0f0bc0330fccff
noncomputable def c3187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3187tl c3187tr
noncomputable def c3187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3187t⟩
theorem c3187tl_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tl.values = true := by
  decide +kernel
theorem c3187tr_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tr.values = true := by
  decide +kernel
theorem c3187t_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3187tl c3187tr (by decide +kernel) c3187tl_closed c3187tr_closed
noncomputable def c3187 : VerifiedNonhalting4 := ⟨c3187M,
  GhostNGram.check_neverHalts c3187M c3187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3187t_closed)⟩
noncomputable def c3188M : Machine 4 := unpackMachine4 18387991217
noncomputable def c3188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03ffcc3f00ff0330fcf3d0f080f100c033030f40ce
noncomputable def c3188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3188t⟩
theorem c3188t_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188t.values = true := by
  decide +kernel
noncomputable def c3188 : VerifiedNonhalting4 := ⟨c3188M,
  GhostNGram.check_neverHalts c3188M c3188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3188t_closed)⟩
noncomputable def c3189M : Machine 4 := unpackMachine4 18368799217
noncomputable def c3189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff00cc3f30f403003c43c2
noncomputable def c3189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3189t⟩
theorem c3189t_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189t.values = true := by
  decide +kernel
noncomputable def c3189 : VerifiedNonhalting4 := ⟨c3189M,
  GhostNGram.check_neverHalts c3189M c3189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3189t_closed)⟩
noncomputable def c3190M : Machine 4 := unpackMachine4 18435847337
noncomputable def c3190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc430f1033c40fcc0333003cc003c4cff0333c0c3f003cc00030300c00330303c000cc
noncomputable def c3190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc3f3f003fc303f3cf0cffc30ccfcf0c303f38f0030fc3803c20c038330e00f38fcc3
noncomputable def c3190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c3190tl c3190tr
noncomputable def c3190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c3190t⟩
theorem c3190tl_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190tl.values = true := by
  decide +kernel
theorem c3190tr_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190tr.values = true := by
  decide +kernel
theorem c3190t_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c3190tl c3190tr (by decide +kernel) c3190tl_closed c3190tr_closed
noncomputable def c3190 : VerifiedNonhalting4 := ⟨c3190M,
  GhostNGram.check_neverHalts c3190M c3190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3190t_closed)⟩
noncomputable def c3191M : Machine 4 := unpackMachine4 18451847237
noncomputable def c3191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc3c200c000c03c4c0e
noncomputable def c3191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3191t⟩
theorem c3191t_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191t.values = true := by
  decide +kernel
noncomputable def c3191 : VerifiedNonhalting4 := ⟨c3191M,
  GhostNGram.check_neverHalts c3191M c3191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3191t_closed)⟩
noncomputable def c3192M : Machine 4 := unpackMachine4 18451847257
noncomputable def c3192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffc033038c0300fc0c20f0803100c000c03c400e
noncomputable def c3192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3192t⟩
theorem c3192t_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192t.values = true := by
  decide +kernel
noncomputable def c3192 : VerifiedNonhalting4 := ⟨c3192M,
  GhostNGram.check_neverHalts c3192M c3192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3192t_closed)⟩
noncomputable def c3193M : Machine 4 := unpackMachine4 18451847277
noncomputable def c3193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc003f00cc3f00083c200c000c03c4c0e
noncomputable def c3193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3193t⟩
theorem c3193t_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193t.values = true := by
  decide +kernel
noncomputable def c3193 : VerifiedNonhalting4 := ⟨c3193M,
  GhostNGram.check_neverHalts c3193M c3193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3193t_closed)⟩
noncomputable def c3194M : Machine 4 := unpackMachine4 18451847297
noncomputable def c3194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc003f00cc3f00083c200c000c03c4c0e
noncomputable def c3194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3194t⟩
theorem c3194t_closed : every (GhostNGram.checkLocal c3194M c3194S 1) c3194t.values = true := by
  decide +kernel
noncomputable def c3194 : VerifiedNonhalting4 := ⟨c3194M,
  GhostNGram.check_neverHalts c3194M c3194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3194t_closed)⟩
noncomputable def c3195M : Machine 4 := unpackMachine4 18451847337
noncomputable def c3195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc3c200c000c03c4c0e
noncomputable def c3195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3195t⟩
theorem c3195t_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195t.values = true := by
  decide +kernel
noncomputable def c3195 : VerifiedNonhalting4 := ⟨c3195M,
  GhostNGram.check_neverHalts c3195M c3195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3195t_closed)⟩
noncomputable def c3196M : Machine 4 := unpackMachine4 18451847357
noncomputable def c3196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffc033038c0300fc0c20f0803100c000c03c400e
noncomputable def c3196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3196t⟩
theorem c3196t_closed : every (GhostNGram.checkLocal c3196M c3196S 1) c3196t.values = true := by
  decide +kernel
noncomputable def c3196 : VerifiedNonhalting4 := ⟨c3196M,
  GhostNGram.check_neverHalts c3196M c3196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3196t_closed)⟩
noncomputable def c3197M : Machine 4 := unpackMachine4 18451847377
noncomputable def c3197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc003f00cc3f00083c200c000c03c4c0e
noncomputable def c3197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3197t⟩
theorem c3197t_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197t.values = true := by
  decide +kernel
noncomputable def c3197 : VerifiedNonhalting4 := ⟨c3197M,
  GhostNGram.check_neverHalts c3197M c3197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3197t_closed)⟩
noncomputable def c3198M : Machine 4 := unpackMachine4 18451847397
noncomputable def c3198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc003f00cc3f00083c200c000c03c4c0e
noncomputable def c3198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3198t⟩
theorem c3198t_closed : every (GhostNGram.checkLocal c3198M c3198S 1) c3198t.values = true := by
  decide +kernel
noncomputable def c3198 : VerifiedNonhalting4 := ⟨c3198M,
  GhostNGram.check_neverHalts c3198M c3198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3198t_closed)⟩
noncomputable def c3199M : Machine 4 := unpackMachine4 18451847457
noncomputable def c3199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfff03033bc03f30cc0e03c43c230c40300cc003c3cc4f0e
noncomputable def c3199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3199t⟩
theorem c3199t_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199t.values = true := by
  decide +kernel
noncomputable def c3199 : VerifiedNonhalting4 := ⟨c3199M,
  GhostNGram.check_neverHalts c3199M c3199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3199t_closed)⟩
noncomputable def c3200M : Machine 4 := unpackMachine4 18451847477
noncomputable def c3200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff003f00cc3f30083c200c003c03c4c0e
noncomputable def c3200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3200t⟩
theorem c3200t_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200t.values = true := by
  decide +kernel
noncomputable def c3200 : VerifiedNonhalting4 := ⟨c3200M,
  GhostNGram.check_neverHalts c3200M c3200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3200t_closed)⟩
noncomputable def c3201M : Machine 4 := unpackMachine4 18451847497
noncomputable def c3201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc03f00cc3f0f0800e00c003c03c4c0e
noncomputable def c3201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3201t⟩
theorem c3201t_closed : every (GhostNGram.checkLocal c3201M c3201S 1) c3201t.values = true := by
  decide +kernel
noncomputable def c3201 : VerifiedNonhalting4 := ⟨c3201M,
  GhostNGram.check_neverHalts c3201M c3201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3201t_closed)⟩
noncomputable def c3202M : Machine 4 := unpackMachine4 18451847537
noncomputable def c3202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c43fc33f3cfc3ff0c3cf0f03f000c00f000f00fc
noncomputable def c3202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc0e0f08c0ef00c0ff
noncomputable def c3202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3202tl c3202tr
noncomputable def c3202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3202t⟩
theorem c3202tl_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202tl.values = true := by
  decide +kernel
theorem c3202tr_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202tr.values = true := by
  decide +kernel
theorem c3202t_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3202tl c3202tr (by decide +kernel) c3202tl_closed c3202tr_closed
noncomputable def c3202 : VerifiedNonhalting4 := ⟨c3202M,
  GhostNGram.check_neverHalts c3202M c3202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3202t_closed)⟩
noncomputable def c3203M : Machine 4 := unpackMachine4 18451847557
noncomputable def c3203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc3c200c003c03c4c0e
noncomputable def c3203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3203t⟩
theorem c3203t_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203t.values = true := by
  decide +kernel
noncomputable def c3203 : VerifiedNonhalting4 := ⟨c3203M,
  GhostNGram.check_neverHalts c3203M c3203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3203t_closed)⟩
noncomputable def c3204M : Machine 4 := unpackMachine4 18451847577
noncomputable def c3204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff300fc0300fc3c200380f100c003c0308c0e
noncomputable def c3204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3204t⟩
theorem c3204t_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204t.values = true := by
  decide +kernel
noncomputable def c3204 : VerifiedNonhalting4 := ⟨c3204M,
  GhostNGram.check_neverHalts c3204M c3204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3204t_closed)⟩
noncomputable def c3205M : Machine 4 := unpackMachine4 18451847597
noncomputable def c3205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc03030cc3f0c083c200c003c03c4c0e
noncomputable def c3205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3205t⟩
theorem c3205t_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205t.values = true := by
  decide +kernel
noncomputable def c3205 : VerifiedNonhalting4 := ⟨c3205M,
  GhostNGram.check_neverHalts c3205M c3205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3205t_closed)⟩
noncomputable def c3206M : Machine 4 := unpackMachine4 18455095217
noncomputable def c3206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc3c200c00f10034c0e
noncomputable def c3206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3206t⟩
theorem c3206t_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206t.values = true := by
  decide +kernel
noncomputable def c3206 : VerifiedNonhalting4 := ⟨c3206M,
  GhostNGram.check_neverHalts c3206M c3206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3206t_closed)⟩
noncomputable def c3207M : Machine 4 := unpackMachine4 18467871217
noncomputable def c3207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203370cd33340f100c0c30f0c30f1
noncomputable def c3207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fcc3e3f0803ec0fbc03
noncomputable def c3207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3207tl c3207tr
noncomputable def c3207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3207t⟩
theorem c3207tl_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207tl.values = true := by
  decide +kernel
theorem c3207tr_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207tr.values = true := by
  decide +kernel
theorem c3207t_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3207tl c3207tr (by decide +kernel) c3207tl_closed c3207tr_closed
noncomputable def c3207 : VerifiedNonhalting4 := ⟨c3207M,
  GhostNGram.check_neverHalts c3207M c3207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3207t_closed)⟩
noncomputable def c3208M : Machine 4 := unpackMachine4 18467903217
noncomputable def c3208tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf100340313fc3ff00cc7f3033c3c3000c0c303cc3cf0
noncomputable def c3208tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3083c20f34fcdff340cd3334f0df03430dfc37ccd
noncomputable def c3208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3208tll c3208tlr
noncomputable def c3208trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cfc33c0ff03330ff3e300c33e30fbc3e3cfbc03
noncomputable def c3208trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcffc3f00fcc3f0cfc0ff
noncomputable def c3208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c3208trl c3208trr
noncomputable def c3208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3208tl c3208tr
noncomputable def c3208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3208t⟩
theorem c3208tll_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tll.values = true := by
  decide +kernel
theorem c3208tlr_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tlr.values = true := by
  decide +kernel
theorem c3208tl_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3208tll c3208tlr (by decide +kernel) c3208tll_closed c3208tlr_closed
theorem c3208trl_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208trl.values = true := by
  decide +kernel
theorem c3208trr_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208trr.values = true := by
  decide +kernel
theorem c3208tr_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c3208trl c3208trr (by decide +kernel) c3208trl_closed c3208trr_closed
theorem c3208t_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3208tl c3208tr (by decide +kernel) c3208tl_closed c3208tr_closed
noncomputable def c3208 : VerifiedNonhalting4 := ⟨c3208M,
  GhostNGram.check_neverHalts c3208M c3208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3208t_closed)⟩
noncomputable def c3209M : Machine 4 := unpackMachine4 18467951217
noncomputable def c3209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fcc3ef0fbc0333f7cfd00c3c3003c43c2
noncomputable def c3209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3209t⟩
theorem c3209t_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209t.values = true := by
  decide +kernel
noncomputable def c3209 : VerifiedNonhalting4 := ⟨c3209M,
  GhostNGram.check_neverHalts c3209M c3209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3209t_closed)⟩
noncomputable def c3210M : Machine 4 := unpackMachine4 18467983217
noncomputable def c3210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf083fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c3210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0fbc0330fccff
noncomputable def c3210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3210tl c3210tr
noncomputable def c3210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3210t⟩
theorem c3210tl_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210tl.values = true := by
  decide +kernel
theorem c3210tr_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210tr.values = true := by
  decide +kernel
theorem c3210t_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3210tl c3210tr (by decide +kernel) c3210tl_closed c3210tr_closed
noncomputable def c3210 : VerifiedNonhalting4 := ⟨c3210M,
  GhostNGram.check_neverHalts c3210M c3210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3210t_closed)⟩
noncomputable def c3211M : Machine 4 := unpackMachine4 18483847237
noncomputable def c3211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30fbc0330fc0f100c000c03303c2
noncomputable def c3211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3211t⟩
theorem c3211t_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211t.values = true := by
  decide +kernel
noncomputable def c3211 : VerifiedNonhalting4 := ⟨c3211M,
  GhostNGram.check_neverHalts c3211M c3211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3211t_closed)⟩
noncomputable def c3212M : Machine 4 := unpackMachine4 18483847337
noncomputable def c3212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03ffcc3f00ff0330fc3c230f80cc00c033003c4f3e
noncomputable def c3212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3212t⟩
theorem c3212t_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212t.values = true := by
  decide +kernel
noncomputable def c3212 : VerifiedNonhalting4 := ⟨c3212M,
  GhostNGram.check_neverHalts c3212M c3212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3212t_closed)⟩
noncomputable def c3213M : Machine 4 := unpackMachine4 18483847377
noncomputable def c3213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc03030cc3f0c083c200c00cc03c4c3e
noncomputable def c3213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3213t⟩
theorem c3213t_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213t.values = true := by
  decide +kernel
noncomputable def c3213 : VerifiedNonhalting4 := ⟨c3213M,
  GhostNGram.check_neverHalts c3213M c3213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3213t_closed)⟩
noncomputable def c3214M : Machine 4 := unpackMachine4 18483847397
noncomputable def c3214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3ffc0fc030c0fcc33cf83c230f80f100c00cc0008003
noncomputable def c3214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3214t⟩
theorem c3214t_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214t.values = true := by
  decide +kernel
noncomputable def c3214 : VerifiedNonhalting4 := ⟨c3214M,
  GhostNGram.check_neverHalts c3214M c3214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3214t_closed)⟩
noncomputable def c3215M : Machine 4 := unpackMachine4 18483847477
noncomputable def c3215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc3c200c00fc03c4c3e
noncomputable def c3215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3215t⟩
theorem c3215t_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215t.values = true := by
  decide +kernel
noncomputable def c3215 : VerifiedNonhalting4 := ⟨c3215M,
  GhostNGram.check_neverHalts c3215M c3215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3215t_closed)⟩
noncomputable def c3216M : Machine 4 := unpackMachine4 18483847497
noncomputable def c3216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc3c200c00fc03c4c3e
noncomputable def c3216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3216t⟩
theorem c3216t_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216t.values = true := by
  decide +kernel
noncomputable def c3216 : VerifiedNonhalting4 := ⟨c3216M,
  GhostNGram.check_neverHalts c3216M c3216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3216t_closed)⟩
noncomputable def c3217M : Machine 4 := unpackMachine4 18483847537
noncomputable def c3217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10f08ffcfff00f133f3cfc00c03f003f03fc
noncomputable def c3217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0fbc0330fccff
noncomputable def c3217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3217tl c3217tr
noncomputable def c3217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3217t⟩
theorem c3217tl_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217tl.values = true := by
  decide +kernel
theorem c3217tr_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217tr.values = true := by
  decide +kernel
theorem c3217t_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3217tl c3217tr (by decide +kernel) c3217tl_closed c3217tr_closed
noncomputable def c3217 : VerifiedNonhalting4 := ⟨c3217M,
  GhostNGram.check_neverHalts c3217M c3217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3217t_closed)⟩
noncomputable def c3218M : Machine 4 := unpackMachine4 18483847577
noncomputable def c3218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc3c200c00fc03c4c3e
noncomputable def c3218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3218t⟩
theorem c3218t_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218t.values = true := by
  decide +kernel
noncomputable def c3218 : VerifiedNonhalting4 := ⟨c3218M,
  GhostNGram.check_neverHalts c3218M c3218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3218t_closed)⟩
noncomputable def c3219M : Machine 4 := unpackMachine4 18483847597
noncomputable def c3219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c3c230fbc3ef3f00f100c00fc33f0302
noncomputable def c3219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0f0cc3ff0fccff
noncomputable def c3219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c3219tl c3219tr
noncomputable def c3219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3219t⟩
theorem c3219tl_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219tl.values = true := by
  decide +kernel
theorem c3219tr_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219tr.values = true := by
  decide +kernel
theorem c3219t_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c3219tl c3219tr (by decide +kernel) c3219tl_closed c3219tr_closed
noncomputable def c3219 : VerifiedNonhalting4 := ⟨c3219M,
  GhostNGram.check_neverHalts c3219M c3219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3219t_closed)⟩
noncomputable def c3220M : Machine 4 := unpackMachine4 18487095217
noncomputable def c3220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03ffcc3f00ff0330fc3c230f80f100c03300334f3e
noncomputable def c3220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3220t⟩
theorem c3220t_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220t.values = true := by
  decide +kernel
noncomputable def c3220 : VerifiedNonhalting4 := ⟨c3220M,
  GhostNGram.check_neverHalts c3220M c3220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3220t_closed)⟩
noncomputable def c3221M : Machine 4 := unpackMachine4 18624655237
noncomputable def c3221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ffff0b3c23f0bc33f3370f1333700c00c3c3003c43c2
noncomputable def c3221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3221t⟩
theorem c3221t_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221t.values = true := by
  decide +kernel
noncomputable def c3221 : VerifiedNonhalting4 := ⟨c3221M,
  GhostNGram.check_neverHalts c3221M c3221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3221t_closed)⟩
noncomputable def c3222M : Machine 4 := unpackMachine4 18624655257
noncomputable def c3222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308ccdf3340c200c40f100c3c30c0330f1
noncomputable def c3222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00fcc3f03fcc33cf08fc2ff0bc33
noncomputable def c3222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3222tl c3222tr
noncomputable def c3222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3222t⟩
theorem c3222tl_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tl.values = true := by
  decide +kernel
theorem c3222tr_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tr.values = true := by
  decide +kernel
theorem c3222t_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3222tl c3222tr (by decide +kernel) c3222tl_closed c3222tr_closed
noncomputable def c3222 : VerifiedNonhalting4 := ⟨c3222M,
  GhostNGram.check_neverHalts c3222M c3222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3222t_closed)⟩
noncomputable def c3223M : Machine 4 := unpackMachine4 18624655277
noncomputable def c3223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd003300c00c0c30f0c00f1
noncomputable def c3223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ff3f0bfc200083c2cf08033
noncomputable def c3223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3223tl c3223tr
noncomputable def c3223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3223t⟩
theorem c3223tl_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tl.values = true := by
  decide +kernel
theorem c3223tr_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tr.values = true := by
  decide +kernel
theorem c3223t_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3223tl c3223tr (by decide +kernel) c3223tl_closed c3223tr_closed
noncomputable def c3223 : VerifiedNonhalting4 := ⟨c3223M,
  GhostNGram.check_neverHalts c3223M c3223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3223t_closed)⟩
noncomputable def c3224M : Machine 4 := unpackMachine4 18624655337
noncomputable def c3224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc3c23337ccdf0cf00c03c7c3000c0c3000300cd
noncomputable def c3224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3224t⟩
theorem c3224t_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224t.values = true := by
  decide +kernel
noncomputable def c3224 : VerifiedNonhalting4 := ⟨c3224M,
  GhostNGram.check_neverHalts c3224M c3224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3224t_closed)⟩
noncomputable def c3225M : Machine 4 := unpackMachine4 18624655377
noncomputable def c3225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33400203370cd333700c03c7c3000c0c3000330f1
noncomputable def c3225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0cfc3330fcfc2ff083c2300bc02cf08033
noncomputable def c3225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c3225tl c3225tr
noncomputable def c3225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3225t⟩
theorem c3225tl_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225tl.values = true := by
  decide +kernel
theorem c3225tr_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225tr.values = true := by
  decide +kernel
theorem c3225t_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c3225tl c3225tr (by decide +kernel) c3225tl_closed c3225tr_closed
noncomputable def c3225 : VerifiedNonhalting4 := ⟨c3225M,
  GhostNGram.check_neverHalts c3225M c3225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3225t_closed)⟩
noncomputable def c3226M : Machine 4 := unpackMachine4 18624655477
noncomputable def c3226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd00f303c00c0c30f0c00f1
noncomputable def c3226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ff3f0bfc230083c2cf0b033
noncomputable def c3226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3226tl c3226tr
noncomputable def c3226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3226t⟩
theorem c3226tl_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226tl.values = true := by
  decide +kernel
theorem c3226tr_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226tr.values = true := by
  decide +kernel
theorem c3226t_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3226tl c3226tr (by decide +kernel) c3226tl_closed c3226tr_closed
noncomputable def c3226 : VerifiedNonhalting4 := ⟨c3226M,
  GhostNGram.check_neverHalts c3226M c3226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3226t_closed)⟩
noncomputable def c3227M : Machine 4 := unpackMachine4 18624655537
noncomputable def c3227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f10ff00fcc3f33fcffc03f03fc0cf000c3c30f3c303c
noncomputable def c3227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fc3c2f0ccfcdf3343cdff37c3f
noncomputable def c3227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3227tl c3227tr
noncomputable def c3227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3227t⟩
theorem c3227tl_closed : every (GhostNGram.checkLocal c3227M c3227S 1) c3227tl.values = true := by
  decide +kernel
theorem c3227tr_closed : every (GhostNGram.checkLocal c3227M c3227S 1) c3227tr.values = true := by
  decide +kernel
theorem c3227t_closed : every (GhostNGram.checkLocal c3227M c3227S 1) c3227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3227tl c3227tr (by decide +kernel) c3227tl_closed c3227tr_closed
noncomputable def c3227 : VerifiedNonhalting4 := ⟨c3227M,
  GhostNGram.check_neverHalts c3227M c3227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3227t_closed)⟩
noncomputable def c3228M : Machine 4 := unpackMachine4 18624655577
noncomputable def c3228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc23337ccd33080f100c3c30c0f30f1
noncomputable def c3228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0fcc3f03fcc33cf08fc2ff0bc33
noncomputable def c3228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3228tl c3228tr
noncomputable def c3228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3228t⟩
theorem c3228tl_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tl.values = true := by
  decide +kernel
theorem c3228tr_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tr.values = true := by
  decide +kernel
theorem c3228t_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3228tl c3228tr (by decide +kernel) c3228tl_closed c3228tr_closed
noncomputable def c3228 : VerifiedNonhalting4 := ⟨c3228M,
  GhostNGram.check_neverHalts c3228M c3228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3228t_closed)⟩
noncomputable def c3229M : Machine 4 := unpackMachine4 18624663217
noncomputable def c3229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308ccdf3340c203c70f100c3c3000c700d
noncomputable def c3229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00fcc3f03fcc33cf08fc2ff0bc33
noncomputable def c3229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3229tl c3229tr
noncomputable def c3229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3229t⟩
theorem c3229tl_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229tl.values = true := by
  decide +kernel
theorem c3229tr_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229tr.values = true := by
  decide +kernel
theorem c3229t_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3229tl c3229tr (by decide +kernel) c3229tl_closed c3229tr_closed
noncomputable def c3229 : VerifiedNonhalting4 := ⟨c3229M,
  GhostNGram.check_neverHalts c3229M c3229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3229t_closed)⟩
noncomputable def c3230M : Machine 4 := unpackMachine4 18627871217
noncomputable def c3230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ffc038fc2ff0bc330f08ccdf3340f100c3c30c3c73c2
noncomputable def c3230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3230t⟩
theorem c3230t_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230t.values = true := by
  decide +kernel
noncomputable def c3230 : VerifiedNonhalting4 := ⟨c3230M,
  GhostNGram.check_neverHalts c3230M c3230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3230t_closed)⟩
noncomputable def c3231M : Machine 4 := unpackMachine4 18631071217
noncomputable def c3231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bccd030b0c203c70f100c3c3000c4ccd
noncomputable def c3231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00fcc3f03fcc333f0bfc2c03bc33
noncomputable def c3231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3231tl c3231tr
noncomputable def c3231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3231t⟩
theorem c3231tl_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tl.values = true := by
  decide +kernel
theorem c3231tr_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tr.values = true := by
  decide +kernel
theorem c3231t_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3231tl c3231tr (by decide +kernel) c3231tl_closed c3231tr_closed
noncomputable def c3231 : VerifiedNonhalting4 := ⟨c3231M,
  GhostNGram.check_neverHalts c3231M c3231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3231t_closed)⟩
noncomputable def c3232M : Machine 4 := unpackMachine4 18634271217
noncomputable def c3232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c3232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ff003b00ecf08fc2ff08033
noncomputable def c3232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3232tl c3232tr
noncomputable def c3232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3232t⟩
theorem c3232tl_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tl.values = true := by
  decide +kernel
theorem c3232tr_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tr.values = true := by
  decide +kernel
theorem c3232t_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3232tl c3232tr (by decide +kernel) c3232tl_closed c3232tr_closed
noncomputable def c3232 : VerifiedNonhalting4 := ⟨c3232M,
  GhostNGram.check_neverHalts c3232M c3232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3232t_closed)⟩
noncomputable def c3233M : Machine 4 := unpackMachine4 18637471217
noncomputable def c3233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c3233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0ccc3f03ff00e3f0bfc20038033
noncomputable def c3233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3233tl c3233tr
noncomputable def c3233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3233t⟩
theorem c3233tl_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tl.values = true := by
  decide +kernel
theorem c3233tr_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tr.values = true := by
  decide +kernel
theorem c3233t_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3233tl c3233tr (by decide +kernel) c3233tl_closed c3233tr_closed
noncomputable def c3233 : VerifiedNonhalting4 := ⟨c3233M,
  GhostNGram.check_neverHalts c3233M c3233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3233t_closed)⟩
noncomputable def c3234M : Machine 4 := unpackMachine4 18643871217
noncomputable def c3234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ff00e0f0800ef0cc0cd3337c3000c0c3003c7ccd
noncomputable def c3234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3234t⟩
theorem c3234t_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234t.values = true := by
  decide +kernel
noncomputable def c3234 : VerifiedNonhalting4 := ⟨c3234M,
  GhostNGram.check_neverHalts c3234M c3234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3234t_closed)⟩
noncomputable def c3235M : Machine 4 := unpackMachine4 18650271217
noncomputable def c3235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc008c023337ccd000b0f10337c3000c0c3003c70cd
noncomputable def c3235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0cfc3330fc00ec038fc20f0b3c2ff08033
noncomputable def c3235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c3235tl c3235tr
noncomputable def c3235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3235t⟩
theorem c3235tl_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235tl.values = true := by
  decide +kernel
theorem c3235tr_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235tr.values = true := by
  decide +kernel
theorem c3235t_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c3235tl c3235tr (by decide +kernel) c3235tl_closed c3235tr_closed
noncomputable def c3235 : VerifiedNonhalting4 := ⟨c3235M,
  GhostNGram.check_neverHalts c3235M c3235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3235t_closed)⟩
noncomputable def c3236M : Machine 4 := unpackMachine4 18653471217
noncomputable def c3236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03ff00e30cfc333337ccd00c3c3003c43c2
noncomputable def c3236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3236t⟩
theorem c3236t_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236t.values = true := by
  decide +kernel
noncomputable def c3236 : VerifiedNonhalting4 := ⟨c3236M,
  GhostNGram.check_neverHalts c3236M c3236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3236t_closed)⟩
noncomputable def c3237M : Machine 4 := unpackMachine4 18659871217
noncomputable def c3237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340f100c0c30f0c30f1
noncomputable def c3237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0ccc3f03fc03ecf08fc2ff0b03e
noncomputable def c3237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3237tl c3237tr
noncomputable def c3237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3237t⟩
theorem c3237tl_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237tl.values = true := by
  decide +kernel
theorem c3237tr_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237tr.values = true := by
  decide +kernel
theorem c3237t_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3237tl c3237tr (by decide +kernel) c3237tl_closed c3237tr_closed
noncomputable def c3237 : VerifiedNonhalting4 := ⟨c3237M,
  GhostNGram.check_neverHalts c3237M c3237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3237t_closed)⟩
noncomputable def c3238M : Machine 4 := unpackMachine4 18663071217
noncomputable def c3238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33700203370cd33340f1c3c7c3000c0c3030c4c0d
noncomputable def c3238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff00cfc3330ff03e03fbfc2cf08fc200fb0fe
noncomputable def c3238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3238tl c3238tr
noncomputable def c3238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3238t⟩
theorem c3238tl_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238tl.values = true := by
  decide +kernel
theorem c3238tr_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238tr.values = true := by
  decide +kernel
theorem c3238t_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3238tl c3238tr (by decide +kernel) c3238tl_closed c3238tr_closed
noncomputable def c3238 : VerifiedNonhalting4 := ⟨c3238M,
  GhostNGram.check_neverHalts c3238M c3238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3238t_closed)⟩
noncomputable def c3239M : Machine 4 := unpackMachine4 18666271217
noncomputable def c3239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c3239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ff00fb03ecf08fc2ff0b033
noncomputable def c3239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3239tl c3239tr
noncomputable def c3239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3239t⟩
theorem c3239tl_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tl.values = true := by
  decide +kernel
theorem c3239tr_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tr.values = true := by
  decide +kernel
theorem c3239t_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3239tl c3239tr (by decide +kernel) c3239tl_closed c3239tr_closed
noncomputable def c3239 : VerifiedNonhalting4 := ⟨c3239M,
  GhostNGram.check_neverHalts c3239M c3239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3239t_closed)⟩
noncomputable def c3240M : Machine 4 := unpackMachine4 18669471217
noncomputable def c3240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03fcc33ff0b03ef0cf3c2f3343c2c3c4030f0c00f13334fc2
noncomputable def c3240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3240t⟩
theorem c3240t_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240t.values = true := by
  decide +kernel
noncomputable def c3240 : VerifiedNonhalting4 := ⟨c3240M,
  GhostNGram.check_neverHalts c3240M c3240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3240t_closed)⟩
noncomputable def c3241M : Machine 4 := unpackMachine4 18675871217
noncomputable def c3241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcdf3343f133343cdffc03f03fc0cf000c3c30f3c00f1
noncomputable def c3241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ff3fef0cf0fec0f80fe0ffbc3f
noncomputable def c3241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3241tl c3241tr
noncomputable def c3241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3241t⟩
theorem c3241tl_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241tl.values = true := by
  decide +kernel
theorem c3241tr_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241tr.values = true := by
  decide +kernel
theorem c3241t_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3241tl c3241tr (by decide +kernel) c3241tl_closed c3241tr_closed
noncomputable def c3241 : VerifiedNonhalting4 := ⟨c3241M,
  GhostNGram.check_neverHalts c3241M c3241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3241t_closed)⟩
noncomputable def c3242M : Machine 4 := unpackMachine4 18679071217
noncomputable def c3242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303eff343c20f34ccdf334fcd3fc7cf10fc40f100c3c3033c7ff1
noncomputable def c3242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffffef0cf3fec3f83fe3ffbc3f
noncomputable def c3242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3242tl c3242tr
noncomputable def c3242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3242t⟩
theorem c3242tl_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242tl.values = true := by
  decide +kernel
theorem c3242tr_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242tr.values = true := by
  decide +kernel
theorem c3242t_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3242tl c3242tr (by decide +kernel) c3242tl_closed c3242tr_closed
noncomputable def c3242 : VerifiedNonhalting4 := ⟨c3242M,
  GhostNGram.check_neverHalts c3242M c3242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3242t_closed)⟩
noncomputable def c3243M : Machine 4 := unpackMachine4 18682271217
noncomputable def c3243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2f334cc2f30b0f100c3c3003c4ccd
noncomputable def c3243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0fcc3f03fcc333f0bfc2c0fbc33
noncomputable def c3243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3243tl c3243tr
noncomputable def c3243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3243t⟩
theorem c3243tl_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243tl.values = true := by
  decide +kernel
theorem c3243tr_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243tr.values = true := by
  decide +kernel
theorem c3243t_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3243tl c3243tr (by decide +kernel) c3243tl_closed c3243tr_closed
noncomputable def c3243 : VerifiedNonhalting4 := ⟨c3243M,
  GhostNGram.check_neverHalts c3243M c3243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3243t_closed)⟩
noncomputable def c3244M : Machine 4 := unpackMachine4 18624679217
noncomputable def c3244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03ffc33ff08c33c0ff3c2f3343c2c3c4030f0c00f13334fc2
noncomputable def c3244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3244t⟩
theorem c3244t_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244t.values = true := by
  decide +kernel
noncomputable def c3244 : VerifiedNonhalting4 := ⟨c3244M,
  GhostNGram.check_neverHalts c3244M c3244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3244t_closed)⟩
noncomputable def c3245M : Machine 4 := unpackMachine4 18624695257
noncomputable def c3245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdfc300f1c3c730c00c3c300c30f0c
noncomputable def c3245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fffc20f0b3c23f0bc33
noncomputable def c3245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3245tl c3245tr
noncomputable def c3245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3245t⟩
theorem c3245tl_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245tl.values = true := by
  decide +kernel
theorem c3245tr_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245tr.values = true := by
  decide +kernel
theorem c3245t_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3245tl c3245tr (by decide +kernel) c3245tl_closed c3245tr_closed
noncomputable def c3245 : VerifiedNonhalting4 := ⟨c3245M,
  GhostNGram.check_neverHalts c3245M c3245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3245t_closed)⟩
noncomputable def c3246M : Machine 4 := unpackMachine4 18624695277
noncomputable def c3246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd03080f1c3c4ccdcc30f0c00c3c300c33f0c
noncomputable def c3246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03f30fc0ffff08c330f0b3c23f0bc33
noncomputable def c3246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c3246tl c3246tr
noncomputable def c3246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3246t⟩
theorem c3246tl_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tl.values = true := by
  decide +kernel
theorem c3246tr_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tr.values = true := by
  decide +kernel
theorem c3246t_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c3246tl c3246tr (by decide +kernel) c3246tl_closed c3246tr_closed
noncomputable def c3246 : VerifiedNonhalting4 := ⟨c3246M,
  GhostNGram.check_neverHalts c3246M c3246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3246t_closed)⟩
noncomputable def c3247M : Machine 4 := unpackMachine4 18624695297
noncomputable def c3247tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x26a9807653c01a201db0d0068d9f6c348b6767d9ea238980767a89aa767d9ea2389d9f67a89aa601d9ea2389800050c000167eaa622d48000180000000006026a480001809aa600014322d980767a8
noncomputable def c3247tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x54d43b3ed35b350ecfb4d345a000ec95b350003b25c4d4000ec940033ecfd450000fd54a04068d9f67e00000000ca062d9d9f653c8e2601d94f26a9d9f653c8e2767d94f15350003b25
noncomputable def c3247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394847405372) c3247tll c3247tlr
noncomputable def c3247trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x33f5589701a20001a3c0030003897c4d4000120c0006aa530254d4000120cd1680004833470fb3ed371353ecfb4d345afb3ed355353ecfb4d345a3b3ed34d1c0ecfb4d6cd4fb3ed340000065302
noncomputable def c3247trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x345a3b3e7acd16becf9ebc4d4fb3e76d5353ecf9db6cd4fb3e76cd1c3ecf9dbc4d43b3e76d5350ecf9db6cd43b3e76f13500039db54d4000e76db3500039db3470000e76cd1c0ecf9db
noncomputable def c3247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28145854167) c3247trl c3247trr
noncomputable def c3247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3381496970061) c3247tl c3247tr
noncomputable def c3247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb3f567d803b3f557d9e3b3c0018000), (unpackWindows 11 3 5 0x68e2389c5b39aa60344d16e26a6cd4a9a80030000), c3247t⟩
theorem c3247tll_closed : every (GhostNGram.checkLocal c3247M c3247S 2) c3247tll.values = true := by
  decide +kernel
theorem c3247tlr_closed : every (GhostNGram.checkLocal c3247M c3247S 2) c3247tlr.values = true := by
  decide +kernel
theorem c3247tl_closed : every (GhostNGram.checkLocal c3247M c3247S 2) c3247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394847405372) c3247tll c3247tlr (by decide +kernel) c3247tll_closed c3247tlr_closed
theorem c3247trl_closed : every (GhostNGram.checkLocal c3247M c3247S 2) c3247trl.values = true := by
  decide +kernel
theorem c3247trr_closed : every (GhostNGram.checkLocal c3247M c3247S 2) c3247trr.values = true := by
  decide +kernel
theorem c3247tr_closed : every (GhostNGram.checkLocal c3247M c3247S 2) c3247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28145854167) c3247trl c3247trr (by decide +kernel) c3247trl_closed c3247trr_closed
theorem c3247t_closed : every (GhostNGram.checkLocal c3247M c3247S 2) c3247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3381496970061) c3247tl c3247tr (by decide +kernel) c3247tl_closed c3247tr_closed
noncomputable def c3247 : VerifiedNonhalting4 := ⟨c3247M,
  GhostNGram.check_neverHalts c3247M c3247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3247t_closed)⟩
noncomputable def c3248M : Machine 4 := unpackMachine4 18624695337
noncomputable def c3248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3340f13337ccc3c33f0cff33c0c0030c0cf3c0030f0c3f30ffc030c
noncomputable def c3248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fffccc3ffccffcd0f0bc33f3ccf3f
noncomputable def c3248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3248tl c3248tr
noncomputable def c3248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3248t⟩
theorem c3248tl_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248tl.values = true := by
  decide +kernel
theorem c3248tr_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248tr.values = true := by
  decide +kernel
theorem c3248t_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3248tl c3248tr (by decide +kernel) c3248tl_closed c3248tr_closed
noncomputable def c3248 : VerifiedNonhalting4 := ⟨c3248M,
  GhostNGram.check_neverHalts c3248M c3248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3248t_closed)⟩
noncomputable def c3249M : Machine 4 := unpackMachine4 18624695357
noncomputable def c3249tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc30c0cf03030cf3c3ff000c3c30fcc000c
noncomputable def c3249tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd3f34f0dfc34ccd0034c0dff3003103c7c0d
noncomputable def c3249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3249tll c3249tlr
noncomputable def c3249trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff300fccf3f3ccff3f0ccf3303083c230cff33
noncomputable def c3249trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c3249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3249trl c3249trr
noncomputable def c3249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3249tl c3249tr
noncomputable def c3249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3249t⟩
theorem c3249tll_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249tll.values = true := by
  decide +kernel
theorem c3249tlr_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249tlr.values = true := by
  decide +kernel
theorem c3249tl_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3249tll c3249tlr (by decide +kernel) c3249tll_closed c3249tlr_closed
theorem c3249trl_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249trl.values = true := by
  decide +kernel
theorem c3249trr_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249trr.values = true := by
  decide +kernel
theorem c3249tr_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3249trl c3249trr (by decide +kernel) c3249trl_closed c3249trr_closed
theorem c3249t_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3249tl c3249tr (by decide +kernel) c3249tl_closed c3249tr_closed
noncomputable def c3249 : VerifiedNonhalting4 := ⟨c3249M,
  GhostNGram.check_neverHalts c3249M c3249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3249t_closed)⟩
noncomputable def c3250M : Machine 4 := unpackMachine4 18624695397
noncomputable def c3250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c3250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0334ccdf337fcc3c33f0cf3300f1
noncomputable def c3250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c3250tll c3250tlr
noncomputable def c3250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffccfcf3ffcfc330f0803330ccf33
noncomputable def c3250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c3250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3250trl c3250trr
noncomputable def c3250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3250tl c3250tr
noncomputable def c3250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3250t⟩
theorem c3250tll_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250tll.values = true := by
  decide +kernel
theorem c3250tlr_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250tlr.values = true := by
  decide +kernel
theorem c3250tl_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c3250tll c3250tlr (by decide +kernel) c3250tll_closed c3250tlr_closed
theorem c3250trl_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250trl.values = true := by
  decide +kernel
theorem c3250trr_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250trr.values = true := by
  decide +kernel
theorem c3250tr_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3250trl c3250trr (by decide +kernel) c3250trl_closed c3250trr_closed
theorem c3250t_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3250tl c3250tr (by decide +kernel) c3250tl_closed c3250tr_closed
noncomputable def c3250 : VerifiedNonhalting4 := ⟨c3250M,
  GhostNGram.check_neverHalts c3250M c3250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3250t_closed)⟩
noncomputable def c3251M : Machine 4 := unpackMachine4 18624695437
noncomputable def c3251tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c3251tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f13337cfc0cf0f3cfcf3ffc
noncomputable def c3251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c3251tll c3251tlr
noncomputable def c3251trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffcf3ffcfc333f37fcd0f0bf33
noncomputable def c3251trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3251trl c3251trr
noncomputable def c3251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3251tl c3251tr
noncomputable def c3251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3251t⟩
theorem c3251tll_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251tll.values = true := by
  decide +kernel
theorem c3251tlr_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251tlr.values = true := by
  decide +kernel
theorem c3251tl_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c3251tll c3251tlr (by decide +kernel) c3251tll_closed c3251tlr_closed
theorem c3251trl_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251trl.values = true := by
  decide +kernel
theorem c3251trr_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251trr.values = true := by
  decide +kernel
theorem c3251tr_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3251trl c3251trr (by decide +kernel) c3251trl_closed c3251trr_closed
theorem c3251t_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3251tl c3251tr (by decide +kernel) c3251tl_closed c3251tr_closed
noncomputable def c3251 : VerifiedNonhalting4 := ⟨c3251M,
  GhostNGram.check_neverHalts c3251M c3251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3251t_closed)⟩
noncomputable def c3252M : Machine 4 := unpackMachine4 18624695477
noncomputable def c3252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd33080f1c3c4ccdccf0f3c00c3c300cf3f3c
noncomputable def c3252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03f30fc0ffff08c330f0b3c23f0bc33
noncomputable def c3252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c3252tl c3252tr
noncomputable def c3252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3252t⟩
theorem c3252tl_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252tl.values = true := by
  decide +kernel
theorem c3252tr_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252tr.values = true := by
  decide +kernel
theorem c3252t_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c3252tl c3252tr (by decide +kernel) c3252tl_closed c3252tr_closed
noncomputable def c3252 : VerifiedNonhalting4 := ⟨c3252M,
  GhostNGram.check_neverHalts c3252M c3252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3252t_closed)⟩
noncomputable def c3253M : Machine 4 := unpackMachine4 18624695497
noncomputable def c3253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff3ccc3ff0cfccd0f08cf303c4f3cfcf3c3c00c3c300cf0ccd
noncomputable def c3253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3253t⟩
theorem c3253t_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253t.values = true := by
  decide +kernel
noncomputable def c3253 : VerifiedNonhalting4 := ⟨c3253M,
  GhostNGram.check_neverHalts c3253M c3253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3253t_closed)⟩
noncomputable def c3254M : Machine 4 := unpackMachine4 18624695537
noncomputable def c3254tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c0fc3ff0f0f00f000c3c30fcc3cf0
noncomputable def c3254tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfcfcf00fc33f03fc
noncomputable def c3254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c3254tll c3254tlr
noncomputable def c3254trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffccfcf3ffcc3c2f334fcdff37c33
noncomputable def c3254trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3254trl c3254trr
noncomputable def c3254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3254tl c3254tr
noncomputable def c3254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3254t⟩
theorem c3254tll_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tll.values = true := by
  decide +kernel
theorem c3254tlr_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tlr.values = true := by
  decide +kernel
theorem c3254tl_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c3254tll c3254tlr (by decide +kernel) c3254tll_closed c3254tlr_closed
theorem c3254trl_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254trl.values = true := by
  decide +kernel
theorem c3254trr_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254trr.values = true := by
  decide +kernel
theorem c3254tr_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3254trl c3254trr (by decide +kernel) c3254trl_closed c3254trr_closed
theorem c3254t_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3254tl c3254tr (by decide +kernel) c3254tl_closed c3254tr_closed
noncomputable def c3254 : VerifiedNonhalting4 := ⟨c3254M,
  GhostNGram.check_neverHalts c3254M c3254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3254t_closed)⟩
noncomputable def c3255M : Machine 4 := unpackMachine4 18624695557
noncomputable def c3255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3340cd3337ffcfcf3cfc03c433cffc3c3cfcc0030f0c0330f3c0f3c
noncomputable def c3255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fffccc3ffccffcd0f0bc33f3ccf3f
noncomputable def c3255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3255tl c3255tr
noncomputable def c3255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3255t⟩
theorem c3255tl_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tl.values = true := by
  decide +kernel
theorem c3255tr_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tr.values = true := by
  decide +kernel
theorem c3255t_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3255tl c3255tr (by decide +kernel) c3255tl_closed c3255tr_closed
noncomputable def c3255 : VerifiedNonhalting4 := ⟨c3255M,
  GhostNGram.check_neverHalts c3255M c3255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3255t_closed)⟩
noncomputable def c3256M : Machine 4 := unpackMachine4 18624695597
noncomputable def c3256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf337ffcfcf3cfc03c433c30f3c3cf3c0030f0c3f30ffc0f3c
noncomputable def c3256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fffccc3f03cc3c2f0cff33f3ccf3f
noncomputable def c3256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3256tl c3256tr
noncomputable def c3256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3256t⟩
theorem c3256tl_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256tl.values = true := by
  decide +kernel
theorem c3256tr_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256tr.values = true := by
  decide +kernel
theorem c3256t_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3256tl c3256tr (by decide +kernel) c3256tl_closed c3256tr_closed
noncomputable def c3256 : VerifiedNonhalting4 := ⟨c3256M,
  GhostNGram.check_neverHalts c3256M c3256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3256t_closed)⟩
noncomputable def c3257M : Machine 4 := unpackMachine4 18624703217
noncomputable def c3257tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x336201d1f60cd8d1ef7d033623a3df40cd8be8f7d0336201bdf40cd88def7d000000000601ab480001803362000df40cd8bdef7d0
noncomputable def c3257tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd47d2cd40668074b2d000c37d2cd40033df4b350000fa5a66400052d69993362f7d1f60cd8d1f47d80000000ca04cd58003a25
noncomputable def c3257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 882764629976) c3257tll c3257tlr
noncomputable def c3257trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3356000120c000006530200014b4cc080005ad3302019b47be9140668e8fa45019a01be9140668defa45019af7be914066be8fa45
noncomputable def c3257trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19afa5a36c066bdf48db019b47d236c0668e968db000d4b59b3c06680748db000c000da5c0030e966cf000cfa59b3c0668df48db
noncomputable def c3257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27514635663) c3257trl c3257trr
noncomputable def c3257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 820603701) c3257tl c3257tr
noncomputable def c3257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x14b59f4b0e96a3e8f7d06fa00747d1e3a3e8f7bdef1bde01bc0018000), (unpackWindows 4 3 5 0x19a66ac0030000), c3257t⟩
theorem c3257tll_closed : every (GhostNGram.checkLocal c3257M c3257S 2) c3257tll.values = true := by
  decide +kernel
theorem c3257tlr_closed : every (GhostNGram.checkLocal c3257M c3257S 2) c3257tlr.values = true := by
  decide +kernel
theorem c3257tl_closed : every (GhostNGram.checkLocal c3257M c3257S 2) c3257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 882764629976) c3257tll c3257tlr (by decide +kernel) c3257tll_closed c3257tlr_closed
theorem c3257trl_closed : every (GhostNGram.checkLocal c3257M c3257S 2) c3257trl.values = true := by
  decide +kernel
theorem c3257trr_closed : every (GhostNGram.checkLocal c3257M c3257S 2) c3257trr.values = true := by
  decide +kernel
theorem c3257tr_closed : every (GhostNGram.checkLocal c3257M c3257S 2) c3257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27514635663) c3257trl c3257trr (by decide +kernel) c3257trl_closed c3257trr_closed
theorem c3257t_closed : every (GhostNGram.checkLocal c3257M c3257S 2) c3257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 820603701) c3257tl c3257tr (by decide +kernel) c3257tl_closed c3257tr_closed
noncomputable def c3257 : VerifiedNonhalting4 := ⟨c3257M,
  GhostNGram.check_neverHalts c3257M c3257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3257t_closed)⟩
noncomputable def c3258M : Machine 4 := unpackMachine4 18631111217
noncomputable def c3258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f3343c2cf0b0f100c3c3003c4ccd
noncomputable def c3258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fff0e0c3b30e3c3bc33
noncomputable def c3258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3258tl c3258tr
noncomputable def c3258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3258t⟩
theorem c3258tl_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258tl.values = true := by
  decide +kernel
theorem c3258tr_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258tr.values = true := by
  decide +kernel
theorem c3258t_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3258tl c3258tr (by decide +kernel) c3258tl_closed c3258tr_closed
noncomputable def c3258 : VerifiedNonhalting4 := ⟨c3258M,
  GhostNGram.check_neverHalts c3258M c3258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3258t_closed)⟩
noncomputable def c3259M : Machine 4 := unpackMachine4 18634311217
noncomputable def c3259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f080c2c3083c2c3c4ccd00c3c3003c7ccd
noncomputable def c3259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03f30fc0fffc38c330c3b30e3c3bc33
noncomputable def c3259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3259tl c3259tr
noncomputable def c3259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3259t⟩
theorem c3259tl_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259tl.values = true := by
  decide +kernel
theorem c3259tr_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259tr.values = true := by
  decide +kernel
theorem c3259t_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3259tl c3259tr (by decide +kernel) c3259tl_closed c3259tr_closed
noncomputable def c3259 : VerifiedNonhalting4 := ⟨c3259M,
  GhostNGram.check_neverHalts c3259M c3259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3259t_closed)⟩
noncomputable def c3260M : Machine 4 := unpackMachine4 18663111217
noncomputable def c3260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08ccdf334cf100c3c3003c7cf1
noncomputable def c3260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fcffe3cfbf3e0ffbffe
noncomputable def c3260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c3260tl c3260tr
noncomputable def c3260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3260t⟩
theorem c3260tl_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260tl.values = true := by
  decide +kernel
theorem c3260tr_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260tr.values = true := by
  decide +kernel
theorem c3260t_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c3260tl c3260tr (by decide +kernel) c3260tl_closed c3260tr_closed
noncomputable def c3260 : VerifiedNonhalting4 := ⟨c3260M,
  GhostNGram.check_neverHalts c3260M c3260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3260t_closed)⟩
noncomputable def c3261M : Machine 4 := unpackMachine4 18666311217
noncomputable def c3261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f08cc2f3083c2c3c4ccd00c3c3003c7ccd
noncomputable def c3261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03f30fc0fffcf8c330cfb33e3cfbc33
noncomputable def c3261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3261tl c3261tr
noncomputable def c3261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3261t⟩
theorem c3261tl_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261tl.values = true := by
  decide +kernel
theorem c3261tr_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261tr.values = true := by
  decide +kernel
theorem c3261t_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3261tl c3261tr (by decide +kernel) c3261tl_closed c3261tr_closed
noncomputable def c3261 : VerifiedNonhalting4 := ⟨c3261M,
  GhostNGram.check_neverHalts c3261M c3261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3261t_closed)⟩
noncomputable def c3262M : Machine 4 := unpackMachine4 18624719337
noncomputable def c3262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f13334c0c00c3c300033c0c
noncomputable def c3262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3ffcfcc3ff0cccf3f3cc33f
noncomputable def c3262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3262tl c3262tr
noncomputable def c3262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3262t⟩
theorem c3262tl_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tl.values = true := by
  decide +kernel
theorem c3262tr_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tr.values = true := by
  decide +kernel
theorem c3262t_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3262tl c3262tr (by decide +kernel) c3262tl_closed c3262tr_closed
noncomputable def c3262 : VerifiedNonhalting4 := ⟨c3262M,
  GhostNGram.check_neverHalts c3262M c3262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3262t_closed)⟩
noncomputable def c3263M : Machine 4 := unpackMachine4 18624719537
noncomputable def c3263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f3343c20fc7ffc03c4ccd0ff0cfcf3f03f000c3c30f0f0ffc
noncomputable def c3263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cffc3f0cffff3f3ccff330fff3f
noncomputable def c3263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3263tl c3263tr
noncomputable def c3263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3263t⟩
theorem c3263tl_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263tl.values = true := by
  decide +kernel
theorem c3263tr_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263tr.values = true := by
  decide +kernel
theorem c3263t_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3263tl c3263tr (by decide +kernel) c3263tl_closed c3263tr_closed
noncomputable def c3263 : VerifiedNonhalting4 := ⟨c3263M,
  GhostNGram.check_neverHalts c3263M c3263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3263t_closed)⟩
noncomputable def c3264M : Machine 4 := unpackMachine4 18624735277
noncomputable def c3264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd3033c0c00c0c30f0c00f1
noncomputable def c3264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ff3f0bfc2c0083c2cf08033
noncomputable def c3264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3264tl c3264tr
noncomputable def c3264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3264t⟩
theorem c3264tl_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tl.values = true := by
  decide +kernel
theorem c3264tr_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tr.values = true := by
  decide +kernel
theorem c3264t_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3264tl c3264tr (by decide +kernel) c3264tl_closed c3264tr_closed
noncomputable def c3264 : VerifiedNonhalting4 := ⟨c3264M,
  GhostNGram.check_neverHalts c3264M c3264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3264t_closed)⟩
noncomputable def c3265M : Machine 4 := unpackMachine4 18624735337
noncomputable def c3265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0fff3f43c2f0cfc0c03c400c00c3c303030cfd
noncomputable def c3265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3265t⟩
theorem c3265t_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265t.values = true := by
  decide +kernel
noncomputable def c3265 : VerifiedNonhalting4 := ⟨c3265M,
  GhostNGram.check_neverHalts c3265M c3265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3265t_closed)⟩
noncomputable def c3266M : Machine 4 := unpackMachine4 18624735477
noncomputable def c3266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd30f3c3c00c0c30f0c00f1
noncomputable def c3266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ff3f0bfc2f0083c2cf0b033
noncomputable def c3266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3266tl c3266tr
noncomputable def c3266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3266t⟩
theorem c3266tl_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266tl.values = true := by
  decide +kernel
theorem c3266tr_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266tr.values = true := by
  decide +kernel
theorem c3266t_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3266tl c3266tr (by decide +kernel) c3266tl_closed c3266tr_closed
noncomputable def c3266 : VerifiedNonhalting4 := ⟨c3266M,
  GhostNGram.check_neverHalts c3266M c3266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3266t_closed)⟩
noncomputable def c3267M : Machine 4 := unpackMachine4 18624735537
noncomputable def c3267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ff3f43c2f0cc0ff
noncomputable def c3267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3267tl c3267tr
noncomputable def c3267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3267t⟩
theorem c3267tl_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267tl.values = true := by
  decide +kernel
theorem c3267tr_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267tr.values = true := by
  decide +kernel
theorem c3267t_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3267tl c3267tr (by decide +kernel) c3267tl_closed c3267tr_closed
noncomputable def c3267 : VerifiedNonhalting4 := ⟨c3267M,
  GhostNGram.check_neverHalts c3267M c3267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3267t_closed)⟩
noncomputable def c3268M : Machine 4 := unpackMachine4 18631143217
noncomputable def c3268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f403dc0f7c3df0c40f100c3c3030c70f1
noncomputable def c3268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffccef0ccc3f033b0cecf08fc2ff08cce
noncomputable def c3268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3268tl c3268tr
noncomputable def c3268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3268t⟩
theorem c3268tl_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268tl.values = true := by
  decide +kernel
theorem c3268tr_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268tr.values = true := by
  decide +kernel
theorem c3268t_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3268tl c3268tr (by decide +kernel) c3268tl_closed c3268tr_closed
noncomputable def c3268 : VerifiedNonhalting4 := ⟨c3268M,
  GhostNGram.check_neverHalts c3268M c3268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3268t_closed)⟩
noncomputable def c3269M : Machine 4 := unpackMachine4 18634343217
noncomputable def c3269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f40fdc3f40f1c3c7c3000c0c30f0c4c3d
noncomputable def c3269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff00cfc3330ff00e3338fc20f0b3c2ff0bcce
noncomputable def c3269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c3269tl c3269tr
noncomputable def c3269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3269t⟩
theorem c3269tl_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269tl.values = true := by
  decide +kernel
theorem c3269tr_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269tr.values = true := by
  decide +kernel
theorem c3269t_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c3269tl c3269tr (by decide +kernel) c3269tl_closed c3269tr_closed
noncomputable def c3269 : VerifiedNonhalting4 := ⟨c3269M,
  GhostNGram.check_neverHalts c3269M c3269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3269t_closed)⟩
noncomputable def c3270M : Machine 4 := unpackMachine4 18637543217
noncomputable def c3270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf08cfdf3f43c203c70f100c3c30f0c7c3d
noncomputable def c3270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0fcc3f03fcc33ff08ccef33bc33
noncomputable def c3270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3270tl c3270tr
noncomputable def c3270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3270t⟩
theorem c3270tl_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270tl.values = true := by
  decide +kernel
theorem c3270tr_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270tr.values = true := by
  decide +kernel
theorem c3270t_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3270tl c3270tr (by decide +kernel) c3270tl_closed c3270tr_closed
noncomputable def c3270 : VerifiedNonhalting4 := ⟨c3270M,
  GhostNGram.check_neverHalts c3270M c3270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3270t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
