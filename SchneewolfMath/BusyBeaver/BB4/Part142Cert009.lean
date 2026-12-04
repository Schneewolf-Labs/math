import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c518M : Machine 4 := unpackMachine4 21244643237
noncomputable def c518tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc0ccf000fc0c0f0000c30030c03c30cf0
noncomputable def c518tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc330cf0c0fc30c30cc3fc0cff030030330c
noncomputable def c518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c518tll c518tlr
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc0cf300fcc0cf203cc83f3203cf8033233f043fc10cf0400c130304c3c103f043332
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c518t⟩
theorem c518tll_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tll.values = true := by
  decide +kernel
theorem c518tlr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tlr.values = true := by
  decide +kernel
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c518tll c518tlr (by decide +kernel) c518tll_closed c518tlr_closed
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 2) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 22524643237
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc330cf0c0fc30c30c33fc0c00c0cc30c3f0333c303f0303c00030c00c300f0c33c30ff0
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc0cf300fcc0cf203cc83f3203cf8033233f043fc130f0400c13030403c10cf043332
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 767843237
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccfc10304cc10ccb3f0303333000c3030c3c0f0c
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 1987043257
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04001c00430c00c000c3030f0c
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3203ccc3203070c100c8332
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 3267051257
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13c33001cc043f000c033003c0c0c
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cc8f3203cc30d0f073c10034c32
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 3267067257
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cb30d00cb00dc30400d0c3730133330013c300303033c0cfc300c1
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccfcfcfcf30fcc0cfc3cc0f203ccf320ccb332fcc8cf3
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 3267091257
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cc830d30c8f32c3073010304f0c00c0c0cc00400d
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 3267099257
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3203ccc320c340320ccb0c1cc040c100040303030f0cc00400d
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 3267171257
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3073010304f0c00c00f03033001
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3203ccc32cf0403d0cf4332
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 3267179257
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cc833d30c8f32c3073010304f0c00c0c0cc00403d
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 4550243257
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13c33001cc043f000c033003c0c0c
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf003830e03cc3320f073c130c8f32
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 4553443257
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304301cc0400100c0c0c3c33001
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c30e03ccf3200c8c320cc800e
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 4566243257
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf00383323cc830ec3073010304f0c00c0c0cc004c32
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 4569443257
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c30e03ccf3230c8332003b0c1cc040c100040303030f0cc004032
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 4572643257
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0c380f33cc8c320cc800ec3073010304f0c00c0c0cc004032
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 4585443257
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c0700100c0c0c3c30c01
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33e03ccf323304c320cc803e
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 4588643257
noncomputable def c534tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c0073010304f0c00c0c0cf033f0c
noncomputable def c534tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8cf2f3c8f32f0c8332cccbf32
noncomputable def c534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c534tll c534tlr
noncomputable def c534trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c3f80f3c3ccf3e30f833eccf80fe
noncomputable def c534trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c534trl c534trr
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c534t⟩
theorem c534tll_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tll.values = true := by
  decide +kernel
theorem c534tlr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tlr.values = true := by
  decide +kernel
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c534tll c534tlr (by decide +kernel) c534tll_closed c534tlr_closed
theorem c534trl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534trl.values = true := by
  decide +kernel
theorem c534trr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534trr.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c534trl c534trr (by decide +kernel) c534trl_closed c534trr_closed
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 4598243257
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3073010304f0c00c00f03033001
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33e03ccf32cf04c320cc803e
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 4601443257
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf00f83323cc833ec3073010304f0c00c0c0cc004c32
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 4607843257
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf00f83323cc833ec3073010304f0c00c0c0cc004c32
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 5827051257
noncomputable def c538tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c33f0cf03000c303030c0fc00f033c033000c0c303cc0ff0
noncomputable def c538tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xdc0343c103070c1cf070010c04fcc33303cc0007301
noncomputable def c538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c538tll c538tlr
noncomputable def c538trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc8033cccbc320cc8f32c0cb3cd00cb0cdcc340cd0f34c32
noncomputable def c538trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cf0c3f30fc33c3f3003ccf303cf0f3f3cf00f
noncomputable def c538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c538trl c538trr
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c538t⟩
theorem c538tll_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tll.values = true := by
  decide +kernel
theorem c538tlr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tlr.values = true := by
  decide +kernel
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c538tll c538tlr (by decide +kernel) c538tll_closed c538tlr_closed
theorem c538trl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538trl.values = true := by
  decide +kernel
theorem c538trr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538trr.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c538trl c538trr (by decide +kernel) c538trl_closed c538trr_closed
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 5827091257
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c103070c1c004ccc3f333013030cf03fc033000c0c303cc0f0c
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf003c30f03cc0330ccc3f30ccb3cd30cb0cdcc340cd0f34f32
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 5827099257
noncomputable def c540tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x90d87147c6964400d34d81a5910d34d3606964534d34d8000090031141c0000000000c01a591000003006964400002831a5910000d360
noncomputable def c540tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1a85361c51f000214d87147c69685361c51f1a6a10d87147c69684361c51f006a10d87147c59a84361c51f000094d87147c
noncomputable def c540tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 141960877180) c540tllll c540tlllr
noncomputable def c540tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x166960034d84559a5800036115a6960000d84501a5800d3611402540000ce1169a85361c51f1644a00000401000000003100406960000d845
noncomputable def c540tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6966800d87165a6964d34d8450006800d8716406964d34d84501a5834d3611566960d34d84569a5834d3611566964d34d845
noncomputable def c540tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 464638155479109) c540tllrl c540tllrr
noncomputable def c540tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 394317953176700) c540tlll c540tllr
noncomputable def c540tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1a59a4d361c5959a6834d87165a69a0d361c590006934d87165a59a0d361c5959a6800d87165a69a00361c590006834d87164069a0d361c59
noncomputable def c540tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x215034d839c5a85400360e710095034d839c4085400360e7159a6934d87165a69a4d361c590095000d839c5685400360e71
noncomputable def c540tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7259790122073) c540tlrll c540tlrlr
noncomputable def c540tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2400ce354800000031070269644000434a968544d360e716a15034d839c402544d360e710215134d839c5a8544d360e71
noncomputable def c540tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x69685360e354800094d838d5200085360e354966a10d838d5200084360e3549a5a10d838d5201a84360e3549a6a10d838d52
noncomputable def c540tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 38881430866) c540tlrrl c540tlrrr
noncomputable def c540tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 396185184898673) c540tlrl c540tlrr
noncomputable def c540tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7258498276441) c540tll c540tlr
noncomputable def c540trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x69a0d871f6a69a58361c7da8001a0d871f6a69668361c7da806960d871f6a59a85360e3549a6a14d838d5200000361c7da966960d871f6a
noncomputable def c540trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1a69361c7da8001a4d871f6a69669361c7da966964d871f6a69a68361c7da800004d871f6a01a59361c7da9a6964d871f6a
noncomputable def c540trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 394286814666602) c540trlll c540trllr
noncomputable def c540trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6800ce58dc000060e35a2769668000458dd66960000111369a69361c7da800000c41c90300001871f240c00000ce35a27
noncomputable def c540trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x59a69360e58dda59a4d83963701a69360e58dda69a0d83963769668360e58dc069a0d83963759a68360e58dc001a4d839637
noncomputable def c540trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 111895877175) c540trlrl c540trlrr
noncomputable def c540trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 394287888408426) c540trll c540trlr
noncomputable def c540trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x166964d36113b59a5834d844eda6960d36113b01a5934d844eda6960036113b01a58000344ec06960036113b59a5800d844ec06960d36113b
noncomputable def c540trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x69a69871f856c069a61c7e15b59a69871f856c001a61c7e15b01a58010d691d669600435a4769a58010d691da59a61c7e15b
noncomputable def c540trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 464639447404859) c540trrll c540trrlr
noncomputable def c540trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x69a69871f85ac069a61c7e16b59a69871f85ac001a61c7e16b01a59871f85ad669661c7e16b69a59871f85ada59a61c7e16b
noncomputable def c540trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x69a69838d6a1c069a60e35a8759a69838d6a1c001a60e35a8701a59838d6a1d669660e35a8769a59838d6a1da59a60e35a87
noncomputable def c540trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1625512583) c540trrrl c540trrrr
noncomputable def c540trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1640489323) c540trrl c540trrr
noncomputable def c540tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 464656632354359) c540trl c540trr
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7289859968338) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0x1361c0d87134d80d36000d84d34c34d30034d360e0d83800ce0031000040000c0000), (unpackWindows 16 3 6 0x69a8566a101a85a5a100085a69a59a68069a69668001a69a59669601a59a591000240000), c540t⟩
theorem c540tllll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tllll.values = true := by
  decide +kernel
theorem c540tlllr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlllr.values = true := by
  decide +kernel
theorem c540tlll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 141960877180) c540tllll c540tlllr (by decide +kernel) c540tllll_closed c540tlllr_closed
theorem c540tllrl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tllrl.values = true := by
  decide +kernel
theorem c540tllrr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tllrr.values = true := by
  decide +kernel
theorem c540tllr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 464638155479109) c540tllrl c540tllrr (by decide +kernel) c540tllrl_closed c540tllrr_closed
theorem c540tll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 394317953176700) c540tlll c540tllr (by decide +kernel) c540tlll_closed c540tllr_closed
theorem c540tlrll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlrll.values = true := by
  decide +kernel
theorem c540tlrlr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlrlr.values = true := by
  decide +kernel
theorem c540tlrl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7259790122073) c540tlrll c540tlrlr (by decide +kernel) c540tlrll_closed c540tlrlr_closed
theorem c540tlrrl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlrrl.values = true := by
  decide +kernel
theorem c540tlrrr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlrrr.values = true := by
  decide +kernel
theorem c540tlrr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 38881430866) c540tlrrl c540tlrrr (by decide +kernel) c540tlrrl_closed c540tlrrr_closed
theorem c540tlr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 396185184898673) c540tlrl c540tlrr (by decide +kernel) c540tlrl_closed c540tlrr_closed
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7258498276441) c540tll c540tlr (by decide +kernel) c540tll_closed c540tlr_closed
theorem c540trlll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trlll.values = true := by
  decide +kernel
theorem c540trllr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trllr.values = true := by
  decide +kernel
theorem c540trll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 394286814666602) c540trlll c540trllr (by decide +kernel) c540trlll_closed c540trllr_closed
theorem c540trlrl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trlrl.values = true := by
  decide +kernel
theorem c540trlrr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trlrr.values = true := by
  decide +kernel
theorem c540trlr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 111895877175) c540trlrl c540trlrr (by decide +kernel) c540trlrl_closed c540trlrr_closed
theorem c540trl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 394287888408426) c540trll c540trlr (by decide +kernel) c540trll_closed c540trlr_closed
theorem c540trrll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trrll.values = true := by
  decide +kernel
theorem c540trrlr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trrlr.values = true := by
  decide +kernel
theorem c540trrl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 464639447404859) c540trrll c540trrlr (by decide +kernel) c540trrll_closed c540trrlr_closed
theorem c540trrrl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trrrl.values = true := by
  decide +kernel
theorem c540trrrr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trrrr.values = true := by
  decide +kernel
theorem c540trrr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1625512583) c540trrrl c540trrrr (by decide +kernel) c540trrrl_closed c540trrrr_closed
theorem c540trr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1640489323) c540trrl c540trrr (by decide +kernel) c540trrl_closed c540trrr_closed
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 464656632354359) c540trl c540trr (by decide +kernel) c540trl_closed c540trr_closed
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7289859968338) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 5827107257
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dc3073c1cc04fccc0040c13c30ff03030f3000c0c3033c0ccc
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c0cf0fcc33303cc00f3cc8c320cc83cd03370cdcf34033
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 5827171257
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf070c10f073013f330010304f0c3fc0c0c33c003030c0f300fc0ccc
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf003c30f03cc0330ccc3f30ccb3fd30cb0fdccf40fd0ff4f32
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 5827187257
noncomputable def c543tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c543tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f703dccf70c1c00730103073c1
noncomputable def c543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c543tll c543tlr
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c30f033c3f30ccc0f3003cff233c83f20cc83fdcff4c323cc8033
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543tll_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tll.values = true := by
  decide +kernel
theorem c543tlr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tlr.values = true := by
  decide +kernel
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c543tll c543tlr (by decide +kernel) c543tll_closed c543tlr_closed
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 8387043257
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033c332c304c323ccb001cc04c0c00c03303c300c1
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 9667043257
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cc803230c8f320304301cc04f0c00c0c0cc0070c1
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 10947043257
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf30c83323ccb3010304f0c00c0c0cc0070c1
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 12227051257
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3010007001033030c3c303cc00303f03fc00f000c033033c0c0c
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0ccc0f30cc803230c8f32033400d0c343c103070c1cf043cd
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 12227091257
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13c33001cc04ff000c033033c0c0c
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33303cc332cf043cd30c8f32
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 12227099257
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c004301cc04c0c00c0cf03fc0f0c
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cc833303ccc32cf043cd00c8332
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 12227107257
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307001cc04c0c00c0cf03fc0f0c
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33303cc332cf043cd30c8f32
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 12227171257
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13c33001cc04ff000c0cf00fc0c0c
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cc833303ccc320f073c10ff4332
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 12227179257
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c0073010304c0c00c0cf03fc0f0c
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33303cc332cf043fd30c8f32
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 12227187257
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f733dc30730103073c13f30f0c3330ff000c0cf03033001
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c0f33fc83330fccf3233c8c320ff73fd0cc83f2
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 14787043257
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff30c83323ccb3010304f0c00c0c0cc0070c1
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 16067067257
noncomputable def c555tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33013333cccc004f0c00c0c0cf033f0c
noncomputable def c555tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323c37f0d00cbc0dc30700d303730d
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c555tll c555tlr
noncomputable def c555trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f303cb0f203ccf32f0c8332cccbf32
noncomputable def c555trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcff3f3cc3f3cfcfff3
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c555t⟩
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tll.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tlr.values = true := by
  decide +kernel
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555trl.values = true := by
  decide +kernel
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555trr.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 16067091257
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c004301cc04f0c00c000c3030001
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3203ccc323034f0d00c8332
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 16067099257
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307301030400100c0c0c3c33001
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3203ccc323034f0d00c8332
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 16067171257
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0730103070c13c300cc00c00f03033001
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0cc8f3203ccf3d00f4c3d0cf4c32
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 16067179257
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30700100c0c0c3c33301
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3203ccc3230f4f3d03f4332
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 17350243257
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc040c13030f0cc0070f00fc333000c303003c33f0
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff303830e3c38c320ccb3c133043c13f04f32
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 17353443257
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff30383323cc8f0ec3073010304f0c00c0c0cc004c32
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 17366243257
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c004301cc04f0c00c000c3030001
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf0e03ccf3200c8c320cc8c0e
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 17372643257
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf0e03cc00e0cc8f32303803203070c1c0040303030f0ccc04c32
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 17375843257
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff03cc03f30383323cc8f0ec3073010304f0c00c0c0cc004c32
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 17385443257
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307301fc0700100c0c0c3c33c01
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e03ccf32f304c320cc8c3e
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 17388643257
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3230cbc320ccb3010304f0c00c0c0cc0070c1
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc0ff33ffcfffcfbcfe30fbc3e3cf80f3
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 17407843257
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff30f83323cc8f3ec3073010304f0c00c0c0cc004c32
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 18627051257
noncomputable def c568tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3330c3c33c0cc030c0c0c33ff0f3c03f0fcc0030f0c033003c000c
noncomputable def c568tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dcf0400dc30730103043c1c007fcc00043ccc333ccccf30301
noncomputable def c568tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c568tll c568tlr
noncomputable def c568trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc8332ccc8c3200cb032f0c8fcd0f373cd333730d03370cdf337fcd
noncomputable def c568trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc3fccfffcffc3f3cfc0ffffcccf3f3cc0f3f0cff33c3ccc3f
noncomputable def c568tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c568trl c568trr
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568tll_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tll.values = true := by
  decide +kernel
theorem c568tlr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tlr.values = true := by
  decide +kernel
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c568tll c568tlr (by decide +kernel) c568tll_closed c568tlr_closed
theorem c568trl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568trl.values = true := by
  decide +kernel
theorem c568trr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568trr.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c568trl c568trr (by decide +kernel) c568trl_closed c568trr_closed
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 18627091257
noncomputable def c569tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0c33cf0ffc0c0c0cc0f3000c0c30f0c3f30
noncomputable def c569tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300dcc370c10f073c1c007301fc33cccff300c1
noncomputable def c569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c569tll c569tlr
noncomputable def c569trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fcc8c32f0c8332cf34fcdc334ccdf337fcd
noncomputable def c569trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcf3ffcfc0ffffccc3ffccc0f3f3cfc3f
noncomputable def c569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c569trl c569trr
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c569t⟩
theorem c569tll_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tll.values = true := by
  decide +kernel
theorem c569tlr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tlr.values = true := by
  decide +kernel
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c569tll c569tlr (by decide +kernel) c569tll_closed c569tlr_closed
theorem c569trl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569trl.values = true := by
  decide +kernel
theorem c569trr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569trr.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c569trl c569trr (by decide +kernel) c569trl_closed c569trr_closed
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 18627099257
noncomputable def c570tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1ce7080409a00037110000000c807778f39c9f0bc540000804000639c201dde33c727c0004f384a1cdde23c727c3778800050c00000000603778800018000120192873778e39c9f0
noncomputable def c570tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xde39ce5dddf78e7397400df278e5d003601e397777d8078e5dddf7c9e3976fbbe393c4506efce4f116fbb8003c450269ce71c441bb8003c4506ef8e4f116fbbf393c45
noncomputable def c570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41443510033) c570tll c570tlr
noncomputable def c570trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdde20011aa8004806e6d200000190e081bbf39ce6dbeefce739b40007384382beef3c739b40004f1ce6d06ef3c739b41bb8f1ce6dddf7ce739740000f1ce6dbeee3c739b4000739ce6d
noncomputable def c570trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1bb808ddc7beee023771c1bbe39c8bb0037ce3aedc1bb80038bb06efce722ec00071cdda7ddf60012edefbb80008930000321d20c00070874830000373769c00d806ebb7
noncomputable def c570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329129170) c570trl c570trr
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3745107549) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1ce731ce4f1c1e39c9e003c7393c727ce38037738400c800100018000), (unpackWindows 7 3 5 0x1bbec00ddf7706efbbc40048000), c570t⟩
theorem c570tll_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tll.values = true := by
  decide +kernel
theorem c570tlr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tlr.values = true := by
  decide +kernel
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41443510033) c570tll c570tlr (by decide +kernel) c570tll_closed c570tlr_closed
theorem c570trl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trl.values = true := by
  decide +kernel
theorem c570trr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trr.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329129170) c570trl c570trr (by decide +kernel) c570trl_closed c570trr_closed
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3745107549) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 18627171257
noncomputable def c571tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c33f0cffc0c0cf033cf00fc3f3000c3c3033c0ff0
noncomputable def c571tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303dccf70c10f073c1c0073010f30fccff300c1
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c571tll c571tlr
noncomputable def c571trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3230cbc320ccb3fd3ff7cfdc3f4cfd0ff7ffd
noncomputable def c571trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcf3ffcfc0ffffccc3ffccc0f3f3cfc3f
noncomputable def c571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c571trl c571trr
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c571t⟩
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tll.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tlr.values = true := by
  decide +kernel
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571trl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571trl.values = true := by
  decide +kernel
theorem c571trr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571trr.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c571trl c571trr (by decide +kernel) c571trl_closed c571trr_closed
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 21187043257
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cc80f330c83c1cf043320307001cc04c0c00c03f03c330c1
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 22467043257
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff0ccb3c130c8f32c3073010304f0c00c0c0cc0043c1
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 23747051257
noncomputable def c574tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f0a006c82c7c1e01b20b2907806c82c4c2801b20b0004cd7381c00000000600004806481c0012c5ce071307806c82c
noncomputable def c574tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c1f35ce0b290a317382c4c1f35ce0b130a317382c4c1ec5ce0b1f07b17382ca41ec5ce0b1f0a317382c
noncomputable def c574tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2820183345196) c574tlll c574tllr
noncomputable def c574tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x260362e9360f800036318520000d8c400000032014c2935ce0b1f0a4d7382ca42935ce0b00980003611
noncomputable def c574tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1201b17080003173382000135cce0a1482e6ba4d8520362e9340982e6ba4d83e0b9ae9340000064382
noncomputable def c574tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2265609452109) c574tlrl c574tlrr
noncomputable def c574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2819593025580) c574tll c574tlr
noncomputable def c574trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c1ec5cd708004b1735c24c1ec5cd709f0a006c5c27c1e01b170a907806c5c24c2801b170a90a006c5c2
noncomputable def c574trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c2935cd709f07cd735c2a41f35cd708004cd735c24c28c5cd709f0a31735c2a428c5cd709307cd735c2
noncomputable def c574trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2819563664834) c574trll c574trlr
noncomputable def c574trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8520362e6fc0980d8b9bf83e0362e6fc0000d8b9a7a42935cd7080000c874830000b99d20c0002e6b9a7
noncomputable def c574trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8520b9adf4c0982e6b7d383e0b9adf4e0f80d8b7d383e0b9ae6fe1482e6b9bf0260362df4e1480d8b7d3
noncomputable def c574trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40850864575) c574trrl c574trrr
noncomputable def c574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2133069346242) c574trl c574trr
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1307683767746) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9ae6c5cc0362e6b1b1601900018000), (unpackWindows 11 3 5 0x14851f0a2614852107c0098520f7c1e983c0048000), c574t⟩
theorem c574tlll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlll.values = true := by
  decide +kernel
theorem c574tllr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tllr.values = true := by
  decide +kernel
theorem c574tll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2820183345196) c574tlll c574tllr (by decide +kernel) c574tlll_closed c574tllr_closed
theorem c574tlrl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlrl.values = true := by
  decide +kernel
theorem c574tlrr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlrr.values = true := by
  decide +kernel
theorem c574tlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2265609452109) c574tlrl c574tlrr (by decide +kernel) c574tlrl_closed c574tlrr_closed
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2819593025580) c574tll c574tlr (by decide +kernel) c574tll_closed c574tlr_closed
theorem c574trll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trll.values = true := by
  decide +kernel
theorem c574trlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trlr.values = true := by
  decide +kernel
theorem c574trl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2819563664834) c574trll c574trlr (by decide +kernel) c574trll_closed c574trlr_closed
theorem c574trrl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trrl.values = true := by
  decide +kernel
theorem c574trrr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trrr.values = true := by
  decide +kernel
theorem c574trr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40850864575) c574trrl c574trrr (by decide +kernel) c574trrl_closed c574trrr_closed
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2133069346242) c574trl c574trr (by decide +kernel) c574trl_closed c574trr_closed
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 2) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1307683767746) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 23747059257
noncomputable def c575tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc522c5de4f3148806c93c4ca2c5de4f2328b17793c001375de471328806c93c00000000600004806491c0012c5de472328806c93c
noncomputable def c575tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc530c5de8b714c006ca2d4cb0c5de8b632c3177a2d0264000d84532c006ca2d8ca375de4f3148dd7793c0000000c80632c006ca2d
noncomputable def c575tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1316639701308) c575tlll c575tllr
noncomputable def c575tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9628362f1740990d8bc5d9464362f1769190d8bc5da464000d8c658a00036318cb175de8b714c5d77a2d9464000d8c698a0003631
noncomputable def c575tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4ca201b17280003177382000175dce08004806c5ca9628bbaf17698a2eebc5d0264bbaf1765192eebc5da464bbaf1740000064382
noncomputable def c575tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2854556843101) c575tlrl c575tlrr
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1317579225645) c575tll c575tlr
noncomputable def c575trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4cb001b1f49328dd775ca8ca375dd72b148dd775ca8ca2c5dd72b148b1775cac52201b1728004b1775ca4ca2c5dd728004dd775ca
noncomputable def c575trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x362ee9f14c5d777d20000321d20c0002ee7483c530c5ddf4932c5d777d2c53001b1f4932c31777d28cb0c5ddf4a32c5d777d2
noncomputable def c575trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2416993290194) c575trll c575trlr
noncomputable def c575trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa628bbaef1e5192eebbc7a464bbaef1e58a2eebbc79628362ef1e98a0d8bbc70264362ef1e5190d8bbc7a464362ef1c0992eebbc7
noncomputable def c575trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x298a2eef8e39464bbbe38e9192eef8e39628bbbe38e98a0d8f8e39464363e38e9190d8f8e39628363e38c0992eef8e3
noncomputable def c575trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41084844259) c575trrl c575trrr
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49200039) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2416053765578) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbaeec5dc0362eeb1b1601900018000), (unpackWindows 13 3 5 0x62988cb0996298a4b14a46528c809962918ca299440048000), c575t⟩
theorem c575tlll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlll.values = true := by
  decide +kernel
theorem c575tllr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tllr.values = true := by
  decide +kernel
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1316639701308) c575tlll c575tllr (by decide +kernel) c575tlll_closed c575tllr_closed
theorem c575tlrl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlrl.values = true := by
  decide +kernel
theorem c575tlrr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlrr.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2854556843101) c575tlrl c575tlrr (by decide +kernel) c575tlrl_closed c575tlrr_closed
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1317579225645) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trll.values = true := by
  decide +kernel
theorem c575trlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trlr.values = true := by
  decide +kernel
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2416993290194) c575trll c575trlr (by decide +kernel) c575trll_closed c575trlr_closed
theorem c575trrl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trrl.values = true := by
  decide +kernel
theorem c575trrr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trrr.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41084844259) c575trrl c575trrr (by decide +kernel) c575trrl_closed c575trrr_closed
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49200039) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2416053765578) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 23747075257
noncomputable def c576tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x25144011d6971145100475a5c45a64000d6971969900035a5c00944011d6970000900311a1c0002443e16871a895000003000000000000c01a889000003006a25400002830000948f85a1c
noncomputable def c576tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1145148f85a5c6514523e16971945110f85a5c6994443e16970945148f85a5c65144349d6970945110f85a5c00944349d697094510d275a5c45144349d6971145110f85a5c
noncomputable def c576tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 444550594648668) c576tlll c576tllr
noncomputable def c576tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1145a000122752516800d289d516a20000de5565a8800037954945a0001227545a880003789596a20000de25895280000100400000000c4010096800034845a65a00002235
noncomputable def c576tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x900348f6a45a88000d5de80000003107020000123e11c09a89500010f2a00968348f8a15145a0d23e28500968010f8a15145a0043e28565168010f8a15945a0d23e285
noncomputable def c576tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 303851759772277) c576tlrl c576tlrr
noncomputable def c576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 464343023508060) c576tll c576tlr
noncomputable def c576trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x6516843e15e29a65a10f8578a65168349d5e28945a10f8578a4516843e15e28025a0d27578a25168349d5e29145a0047578a00968011d5e28945a0047578a65168011d5e29145a0d27578a
noncomputable def c576trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x116a20000d54b45a88010f855d16a200011d3f25a8800d274fd16a200349d3f45a880000544c00000d23e127000003107240c00003e11c9036a2780000343c96a200011d3f
noncomputable def c576trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 447097505581315) c576trll c576trlr
noncomputable def c576trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1145149d5d16b65145275745ac000949d5d16b00945275745ac945149d5d16b45144475745ad945111d5d16b00024475745ac025111d5d16b25144475745ada65111d5d16b
noncomputable def c576trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1945a00d5d98b699680357662d96993e15d16b251680357662d145a00d5d98b65144f85745ada6513e15d16b00944f85745ac94513e15d16b45144f85745ad16993e15d16b
noncomputable def c576trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 464343038021995) c576trrl c576trrr
noncomputable def c576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 447097510027607) c576trl c576trr
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 447097505798010) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x48f8443e10d274011d00348348f0043c000d0031000040000c0000), (unpackWindows 17 3 6 0x196a245a89a65a65169145a25168025a65a6516996a255a651651451451251440251000240000), c576t⟩
theorem c576tlll_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tlll.values = true := by
  decide +kernel
theorem c576tllr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tllr.values = true := by
  decide +kernel
theorem c576tll_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 444550594648668) c576tlll c576tllr (by decide +kernel) c576tlll_closed c576tllr_closed
theorem c576tlrl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tlrl.values = true := by
  decide +kernel
theorem c576tlrr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tlrr.values = true := by
  decide +kernel
theorem c576tlr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 303851759772277) c576tlrl c576tlrr (by decide +kernel) c576tlrl_closed c576tlrr_closed
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 464343023508060) c576tll c576tlr (by decide +kernel) c576tll_closed c576tlr_closed
theorem c576trll_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trll.values = true := by
  decide +kernel
theorem c576trlr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trlr.values = true := by
  decide +kernel
theorem c576trl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 447097505581315) c576trll c576trlr (by decide +kernel) c576trll_closed c576trlr_closed
theorem c576trrl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trrl.values = true := by
  decide +kernel
theorem c576trrr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trrr.values = true := by
  decide +kernel
theorem c576trr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 464343038021995) c576trrl c576trrr (by decide +kernel) c576trrl_closed c576trrr_closed
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 447097510027607) c576trl c576trr (by decide +kernel) c576trl_closed c576trr_closed
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 447097505798010) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 23747091257
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c13f33001cc04c0c3c3033000c0c303cc0ccc
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0ff3cc83f203cf3cd30c80cdc03730dc334332
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
