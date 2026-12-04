import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2639M : Machine 4 := unpackMachine4 14089493397
noncomputable def c2639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c4c031003c4c0f10ccc33330000c3303000cc3300c
noncomputable def c2639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fc330eccc38c03fcc0c8300e303340ccd33337300e
noncomputable def c2639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2639tl c2639tr
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2639t⟩
theorem c2639tl_closed : every (GhostNGram.checkLocal c2639M c2639S 2) c2639tl.values = true := by
  decide +kernel
theorem c2639tr_closed : every (GhostNGram.checkLocal c2639M c2639S 2) c2639tr.values = true := by
  decide +kernel
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 2) c2639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2639tl c2639tr (by decide +kernel) c2639tl_closed c2639tr_closed
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 14089573397
noncomputable def c2640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1cc030c031003c40ff0000c330300cfc03ff0
noncomputable def c2640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff0cf383fce300ff303230ff40ffd33ff4300e
noncomputable def c2640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2640tl c2640tr
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2640t⟩
theorem c2640tl_closed : every (GhostNGram.checkLocal c2640M c2640S 2) c2640tl.values = true := by
  decide +kernel
theorem c2640tr_closed : every (GhostNGram.checkLocal c2640M c2640S 2) c2640tr.values = true := by
  decide +kernel
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 2) c2640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2640tl c2640tr (by decide +kernel) c2640tl_closed c2640tr_closed
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 14089509437
noncomputable def c2641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc30e30c8c0ecc380f1c3c4c3c00c3c30c0c4ccd
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2641t⟩
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  decide +kernel
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 14089597437
noncomputable def c2642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f3f303103c7c3c00c3c3030f0cfc
noncomputable def c2642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffc0fff3f4c32303b0ff
noncomputable def c2642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2642tl c2642tr
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2642t⟩
theorem c2642tl_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tl.values = true := by
  decide +kernel
theorem c2642tr_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tr.values = true := by
  decide +kernel
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2642tl c2642tr (by decide +kernel) c2642tl_closed c2642tr_closed
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 14089469537
noncomputable def c2643tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f0c0fccc0f3f3f00c0f000fcccfc3c3f00cfc303f0000c003f030fc0f3f0
noncomputable def c2643tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff1003373ff1f3fc43ff13ffc40ff1c3fc400f1000c4c031c03c4cff1
noncomputable def c2643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c2643tll c2643tlr
noncomputable def c2643trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330320003bffcdcff34ffcd0c0c8cfcdf3f340fcd30337c0cdc3f343fcd
noncomputable def c2643trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fff03fc00ff3cf3bf3cec03ffc3ce0cf3b03ce0c03803ce30f3b33ce
noncomputable def c2643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c2643trl c2643trr
noncomputable def c2643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c2643tl c2643tr
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2643t⟩
theorem c2643tll_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643tll.values = true := by
  decide +kernel
theorem c2643tlr_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643tlr.values = true := by
  decide +kernel
theorem c2643tl_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c2643tll c2643tlr (by decide +kernel) c2643tll_closed c2643tlr_closed
theorem c2643trl_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643trl.values = true := by
  decide +kernel
theorem c2643trr_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643trr.values = true := by
  decide +kernel
theorem c2643tr_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c2643trl c2643trr (by decide +kernel) c2643trl_closed c2643trr_closed
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c2643tl c2643tr (by decide +kernel) c2643tl_closed c2643tr_closed
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 14089477537
noncomputable def c2644tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc033f0ccfc0f3f0c0fc0c3f0000c0303000fc3c3f0
noncomputable def c2644tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3fff00c0f3303c0ffc33ff0c3fc0cff0f3fc0fff0
noncomputable def c2644tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c2644tlll c2644tllr
noncomputable def c2644tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccff0c3fcf0ff033fccc3f003fc303f3c0fc0c3f303fc
noncomputable def c2644tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc400f1c03c40ff10fff33ffcc3ff0cffcf3ff0c031
noncomputable def c2644tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c2644tlrl c2644tlrr
noncomputable def c2644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c2644tll c2644tlr
noncomputable def c2644trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3700cd30337c0cd3ffc7fff1f3fc43ff1cffc400cd
noncomputable def c2644trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc038ffcdfff373032f3f343fcd03f370fcd33f373fcd
noncomputable def c2644trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c2644trll c2644trlr
noncomputable def c2644trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ffffce000ff003f0ff3b3fceccf38f3cefcf38ffce
noncomputable def c2644trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff03fff0fff33ffcc3fff03fc03ffc0fffc3ff
noncomputable def c2644trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c2644trrl c2644trrr
noncomputable def c2644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c2644trl c2644trr
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2644t⟩
theorem c2644tlll_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tlll.values = true := by
  decide +kernel
theorem c2644tllr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tllr.values = true := by
  decide +kernel
theorem c2644tll_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c2644tlll c2644tllr (by decide +kernel) c2644tlll_closed c2644tllr_closed
theorem c2644tlrl_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tlrl.values = true := by
  decide +kernel
theorem c2644tlrr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tlrr.values = true := by
  decide +kernel
theorem c2644tlr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c2644tlrl c2644tlrr (by decide +kernel) c2644tlrl_closed c2644tlrr_closed
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c2644tll c2644tlr (by decide +kernel) c2644tll_closed c2644tlr_closed
theorem c2644trll_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644trll.values = true := by
  decide +kernel
theorem c2644trlr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644trlr.values = true := by
  decide +kernel
theorem c2644trl_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c2644trll c2644trlr (by decide +kernel) c2644trll_closed c2644trlr_closed
theorem c2644trrl_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644trrl.values = true := by
  decide +kernel
theorem c2644trrr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644trrr.values = true := by
  decide +kernel
theorem c2644trr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c2644trrl c2644trrr (by decide +kernel) c2644trrl_closed c2644trrr_closed
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c2644trl c2644trr (by decide +kernel) c2644trl_closed c2644trr_closed
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 14089557537
noncomputable def c2645tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f030fccffc3303c3c0f333f003fc3f030000c0f0300cfc03ff0
noncomputable def c2645tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ffc3fff00ffc33ff03ffc0cff333fc3c3f003fc30ff0f3fc
noncomputable def c2645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c2645tll c2645tlr
noncomputable def c2645trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffdcc0cbf0fd30ff40ffd0c3f730fd003c40ff1303f4f0fd
noncomputable def c2645trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffcffff30ff0cfff33ff3c0fff03f0cf383fcecc0fcc0ff
noncomputable def c2645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2645trl c2645trr
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2645t⟩
theorem c2645tll_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tll.values = true := by
  decide +kernel
theorem c2645tlr_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tlr.values = true := by
  decide +kernel
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c2645tll c2645tlr (by decide +kernel) c2645tll_closed c2645tlr_closed
theorem c2645trl_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645trl.values = true := by
  decide +kernel
theorem c2645trr_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645trr.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2645trl c2645trr (by decide +kernel) c2645trl_closed c2645trr_closed
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 14089493577
noncomputable def c2646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff0ce03ffc0e30c8c0e033bcf1c3c4cf1c0c4030c0c0c3c03c400d
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2646t⟩
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  decide +kernel
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 18313445377
noncomputable def c2647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff00f00e3038c3f30c80f1c3c403100c0c0cc0c400e
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2647t⟩
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  decide +kernel
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 18313445397
noncomputable def c2648tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c8c031003c4300c000c0000c30033300c
noncomputable def c2648tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fcc03fcc0fcf0030000c3003cc00c003f
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c2648t⟩
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648tl.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648tr.values = true := by
  decide +kernel
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 18313445597
noncomputable def c2649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc0ef00cc3f03c70f100c0c3cc0c4c32
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2649t⟩
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  decide +kernel
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 18633501217
noncomputable def c2650tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7dea01ea3c1f7aea318e87dea3d463a1f7ac7518e87dea01c63a1f7a8e318e800000000601f7480001807dea000e3a1f7ac6318e8
noncomputable def c2650tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x53ee000f4940006b9c61503ee000f494afb8003d250000000ca04000738c2817deb18ea3c1f7aea3a8f001540000a040006b9c281
noncomputable def c2650tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163202042096) c2650tlll c2650tllr
noncomputable def c2650tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ee38c75540fb8071d552bee01c75554fb8071d5500011d738f4002c75ce3d00003d738f40028f5ce3d01543d738f4055475ce3d
noncomputable def c2650tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x53ee3d475554fbea31d5503ee3d47554afb8f51d5553ef18c75540fbea31d5553ee38c75540fbc631d552bef18c7554afbea31d55
noncomputable def c2650tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754721168725) c2650tlrl c2650tlrr
noncomputable def c2650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 783928489) c2650tll c2650tlr
noncomputable def c2650trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15f18eb9740578e3ae5d2a9e38eb974007c63ae5d015e01eb974aa7807ae5d2bef1d475554fbc751d55001e01eb9740078e3ae5d
noncomputable def c2650trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1731d727c80028f5c9f201723d727c8002c75c9f22a8a0000e08002800050e001fa8eb974057ea3ae5d2a9fa8eb974002eb9c9b2
noncomputable def c2650trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732231347805) c2650trll c2650trlr
noncomputable def c2650trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbae4df9c007c75cbcf015f1d72f3c007eb9cbcf2a9e0002e7c0078f5cbcf0154001de5c0006b937970001ce4de5c0578f5cbcf
noncomputable def c2650trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfbc75caf303efa8eabccafbea3aaf303ee3d72bcc0fbc63aaf32bee01eabcc0fb8e3aaf32bee38eabccafbc63aaf3
noncomputable def c2650trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67512019699) c2650trrl c2650trrr
noncomputable def c2650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1441901053059) c2650trl c2650trr
noncomputable def c2650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67586301269) c2650tl c2650tr
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1ae723ae0f5cd47518e871d007a8ea23d47518c6311c6201c40018000), (unpackWindows 9 3 5 0x29f72bee07dcaa780af001e02a80028000), c2650t⟩
theorem c2650tlll_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tlll.values = true := by
  decide +kernel
theorem c2650tllr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tllr.values = true := by
  decide +kernel
theorem c2650tll_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163202042096) c2650tlll c2650tllr (by decide +kernel) c2650tlll_closed c2650tllr_closed
theorem c2650tlrl_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tlrl.values = true := by
  decide +kernel
theorem c2650tlrr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tlrr.values = true := by
  decide +kernel
theorem c2650tlr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754721168725) c2650tlrl c2650tlrr (by decide +kernel) c2650tlrl_closed c2650tlrr_closed
theorem c2650tl_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 783928489) c2650tll c2650tlr (by decide +kernel) c2650tll_closed c2650tlr_closed
theorem c2650trll_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650trll.values = true := by
  decide +kernel
theorem c2650trlr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650trlr.values = true := by
  decide +kernel
theorem c2650trl_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732231347805) c2650trll c2650trlr (by decide +kernel) c2650trll_closed c2650trlr_closed
theorem c2650trrl_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650trrl.values = true := by
  decide +kernel
theorem c2650trrr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650trrr.values = true := by
  decide +kernel
theorem c2650trr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67512019699) c2650trrl c2650trrr (by decide +kernel) c2650trrl_closed c2650trrr_closed
theorem c2650tr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1441901053059) c2650trl c2650trr (by decide +kernel) c2650trl_closed c2650trr_closed
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67586301269) c2650tl c2650tr (by decide +kernel) c2650tl_closed c2650tr_closed
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 18633509217
noncomputable def c2651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf3340f100c3c30c0c70f1
noncomputable def c2651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fff0e0c3b30e3c3bc33
noncomputable def c2651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2651tl c2651tr
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2651t⟩
theorem c2651tl_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tl.values = true := by
  decide +kernel
theorem c2651tr_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tr.values = true := by
  decide +kernel
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2651tl c2651tr (by decide +kernel) c2651tl_closed c2651tr_closed
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 18633581217
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdffc73f13fc703df3c70f133c703100c3c3003c43f1
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff0ccfceff38c3f3338c0ef03bffdcff4ffd30cbcce
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 18633589217
noncomputable def c2653tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f7c0fd3c3f400f1000c3f030300c4c0fd
noncomputable def c2653tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3833ceccf3bf3f20cfcb33f23cfc8300e
noncomputable def c2653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2653tll c2653tlr
noncomputable def c2653trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcf0fffc3fff03f3c0cff033cc0fcc0ff
noncomputable def c2653trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffff3fff3fffccfff3cffff3ff03ffc3fff
noncomputable def c2653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209919) c2653trl c2653trr
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2653t⟩
theorem c2653tll_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tll.values = true := by
  decide +kernel
theorem c2653tlr_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tlr.values = true := by
  decide +kernel
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2653tll c2653tlr (by decide +kernel) c2653tll_closed c2653tlr_closed
theorem c2653trl_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653trl.values = true := by
  decide +kernel
theorem c2653trr_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653trr.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209919) c2653trl c2653trr (by decide +kernel) c2653trl_closed c2653trr_closed
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 18633597217
noncomputable def c2654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfd30c8c0e03c70f100c3c30c0c4cfd
noncomputable def c2654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c2654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2654tl c2654tr
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2654t⟩
theorem c2654tl_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654tl.values = true := by
  decide +kernel
theorem c2654tr_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654tr.values = true := by
  decide +kernel
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2654tl c2654tr (by decide +kernel) c2654tl_closed c2654tr_closed
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 18953445377
noncomputable def c2655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffc330c3b30e30ff0f130cb03100c0ccc03c4c0e
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2655t⟩
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655t.values = true := by
  decide +kernel
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 18953445597
noncomputable def c2656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c3c4c32303b03100c0cfcf3f00f1
noncomputable def c2656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c2656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2656tl c2656tr
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2656t⟩
theorem c2656tl_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tl.values = true := by
  decide +kernel
theorem c2656tr_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tr.values = true := by
  decide +kernel
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2656tl c2656tr (by decide +kernel) c2656tl_closed c2656tr_closed
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 19081493217
noncomputable def c2657tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00d003340cf1003c4c0f1333c43330cccc33030000c0303000cc0c031
noncomputable def c2657tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0fcc0ff0c33b30ce3c0cf300e0cc3b303203334cccd0c03b330e
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2657t⟩
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657tl.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657tr.values = true := by
  decide +kernel
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 19081573217
noncomputable def c2658tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03d303f400f1cffc0c03103fc733f003fc330f0000c030f00cfc03ff0
noncomputable def c2658tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0fcc0ff0cf383fce3c0cc300e0c338cffd30ff40ffdcc0cb30ce
noncomputable def c2658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2658tl c2658tr
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2658t⟩
theorem c2658tl_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658tl.values = true := by
  decide +kernel
theorem c2658tr_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658tr.values = true := by
  decide +kernel
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2658tl c2658tr (by decide +kernel) c2658tl_closed c2658tr_closed
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 20489453277
noncomputable def c2659t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xce303fc0fcdcc0c8300e300c400f1000c033f000f30000d
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2659t⟩
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 2) c2659t.values = true := by
  decide +kernel
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 20489453497
noncomputable def c2660t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ff30320c038c0ff300c400f1000c033f000ff00fcd
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2660t⟩
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 2) c2660t.values = true := by
  decide +kernel
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 20489461217
noncomputable def c2661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc400dcfc70f10fc4ff1c0c7ff000c73f000c03f03fc00f1
noncomputable def c2661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f38ccef33bfce30c8fcdff343cd03370cdcf34c0e
noncomputable def c2661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2661tl c2661tr
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2661t⟩
theorem c2661tl_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tl.values = true := by
  decide +kernel
theorem c2661tr_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tr.values = true := by
  decide +kernel
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2661tl c2661tr (by decide +kernel) c2661tl_closed c2661tr_closed
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 20489469217
noncomputable def c2662tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c400f13cfc3f3f0000c7c3f00cfc303f0000c003f030fc333f0
noncomputable def c2662tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30337c0cdfffc400cdc03343ff1cffc4cff103fc70ff1f3fc4fff1
noncomputable def c2662tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2662tll c2662tlr
noncomputable def c2662trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0038300e0c0cb30320003b3fcd3ff37cfcdc3f34cfcd0ff37ffcd
noncomputable def c2662trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fff03fff3ce003ff00ff0cf3b33cec0f38c3cef0f38f3ce
noncomputable def c2662tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c2662trl c2662trr
noncomputable def c2662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2662tl c2662tr
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2662t⟩
theorem c2662tll_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tll.values = true := by
  decide +kernel
theorem c2662tlr_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tlr.values = true := by
  decide +kernel
theorem c2662tl_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2662tll c2662tlr (by decide +kernel) c2662tll_closed c2662tlr_closed
theorem c2662trl_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662trl.values = true := by
  decide +kernel
theorem c2662trr_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662trr.values = true := by
  decide +kernel
theorem c2662tr_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c2662trl c2662trr (by decide +kernel) c2662trl_closed c2662trr_closed
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2662tl c2662tr (by decide +kernel) c2662tl_closed c2662tr_closed
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 20553477217
noncomputable def c2663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337ff1c0373f1c3c43f13fc70313fc3ff00fc003003c30f0cfc00f1
noncomputable def c2663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff00fffce000c0fff338c0e333bfcdcf34fcd30c8fce
noncomputable def c2663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2663tl c2663tr
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2663t⟩
theorem c2663tl_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tl.values = true := by
  decide +kernel
theorem c2663tr_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tr.values = true := by
  decide +kernel
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2663tl c2663tr (by decide +kernel) c2663tl_closed c2663tr_closed
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 20617477217
noncomputable def c2664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc034ff1ffc43f103c70f1cfc40313fc3ff00fc003003c30f0cfc3031
noncomputable def c2664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffc03fff3800303ffcce3038cceff343cdcf34fcd30c8fce
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2664t⟩
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tl.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tr.values = true := by
  decide +kernel
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 20681477217
noncomputable def c2665tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313fc3ff000c43f000c00f0c3c33f0
noncomputable def c2665tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3700dc334ff1c3c43f1cfc7ff1
noncomputable def c2665tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2665tll c2665tlr
noncomputable def c2665trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce3038ccef338c323f37fcd00c800e
noncomputable def c2665trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc03f000c0c3c30c0ff
noncomputable def c2665tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c2665trl c2665trr
noncomputable def c2665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2665tl c2665tr
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2665t⟩
theorem c2665tll_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665tll.values = true := by
  decide +kernel
theorem c2665tlr_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665tlr.values = true := by
  decide +kernel
theorem c2665tl_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2665tll c2665tlr (by decide +kernel) c2665tll_closed c2665tlr_closed
theorem c2665trl_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665trl.values = true := by
  decide +kernel
theorem c2665trr_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665trr.values = true := by
  decide +kernel
theorem c2665tr_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c2665trl c2665trr (by decide +kernel) c2665trl_closed c2665trr_closed
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2665tl c2665tr (by decide +kernel) c2665tl_closed c2665tr_closed
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 20745477217
noncomputable def c2666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337ff1c0373f1c3c43f13fc70313fc3ff00fc003003c30f0cfc00f1
noncomputable def c2666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff00fffce000c0fff338c0e333bfcdcf34fcd30c8fce
noncomputable def c2666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2666tl c2666tr
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2666t⟩
theorem c2666tl_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tl.values = true := by
  decide +kernel
theorem c2666tr_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tr.values = true := by
  decide +kernel
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2666tl c2666tr (by decide +kernel) c2666tl_closed c2666tr_closed
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 20873477217
noncomputable def c2667tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031cfc0ff0ffc30f000c303003c03f0
noncomputable def c2667tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034ff1ffc43f1c3c4cf1f3c73f1
noncomputable def c2667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2667tll c2667tlr
noncomputable def c2667trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338c0ef03bfcd0f373cd3f34c32
noncomputable def c2667trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc03f3f3bfce000c0ff
noncomputable def c2667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2667trl c2667trr
noncomputable def c2667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2667tl c2667tr
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2667t⟩
theorem c2667tll_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tll.values = true := by
  decide +kernel
theorem c2667tlr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tlr.values = true := by
  decide +kernel
theorem c2667tl_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2667tll c2667tlr (by decide +kernel) c2667tll_closed c2667tlr_closed
theorem c2667trl_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667trl.values = true := by
  decide +kernel
theorem c2667trr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667trr.values = true := by
  decide +kernel
theorem c2667tr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2667trl c2667trr (by decide +kernel) c2667trl_closed c2667trr_closed
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2667tl c2667tr (by decide +kernel) c2667tl_closed c2667tr_closed
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 20937477217
noncomputable def c2668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc034ff1ffc43f103c70f1cfc40313fc3ff00fc003003c30f0cfc3031
noncomputable def c2668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffc03fff3800303ffcce3038cceff343cdcf34fcd30c8fce
noncomputable def c2668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2668tl c2668tr
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2668t⟩
theorem c2668tl_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tl.values = true := by
  decide +kernel
theorem c2668tr_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tr.values = true := by
  decide +kernel
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2668tl c2668tr (by decide +kernel) c2668tl_closed c2668tr_closed
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 21001477217
noncomputable def c2669tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc333f03cfc3f3f030fc3c3f0000c0c0f0f03c033f0
noncomputable def c2669tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c4c031003c700f1cffc0fff033fc3cff00ffc3fff0
noncomputable def c2669tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200688) c2669tlll c2669tllr
noncomputable def c2669tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc4cff1f3fc43ff1fcfc40ff10cfc733f13cfc70ff1
noncomputable def c2669tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f340fcdc3f34cfcdf0334c3cdfffc7c00d30337c3cd
noncomputable def c2669tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2669tlrl c2669tlrr
noncomputable def c2669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c2669tll c2669tlr
noncomputable def c2669trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c38300ecc038030e300cbc032cff34ffcdfff373032
noncomputable def c2669trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3bf0ce0cf3b33ce3cc3bf30ef0c38330eccc38f0ce
noncomputable def c2669trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c2669trll c2669trlr
noncomputable def c2669trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00ff30c33c30ff0c3fff3b00030ff3b3fce3ff3830c3
noncomputable def c2669trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ffc0fffc3ffccfffc0ffcc3ff303ffc0ff00fffc3ff
noncomputable def c2669trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196863) c2669trrl c2669trrr
noncomputable def c2669tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c2669trl c2669trr
noncomputable def c2669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2669tl c2669tr
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2669t⟩
theorem c2669tlll_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tlll.values = true := by
  decide +kernel
theorem c2669tllr_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tllr.values = true := by
  decide +kernel
theorem c2669tll_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200688) c2669tlll c2669tllr (by decide +kernel) c2669tlll_closed c2669tllr_closed
theorem c2669tlrl_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tlrl.values = true := by
  decide +kernel
theorem c2669tlrr_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tlrr.values = true := by
  decide +kernel
theorem c2669tlr_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2669tlrl c2669tlrr (by decide +kernel) c2669tlrl_closed c2669tlrr_closed
theorem c2669tl_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c2669tll c2669tlr (by decide +kernel) c2669tll_closed c2669tlr_closed
theorem c2669trll_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669trll.values = true := by
  decide +kernel
theorem c2669trlr_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669trlr.values = true := by
  decide +kernel
theorem c2669trl_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c2669trll c2669trlr (by decide +kernel) c2669trll_closed c2669trlr_closed
theorem c2669trrl_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669trrl.values = true := by
  decide +kernel
theorem c2669trrr_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669trrr.values = true := by
  decide +kernel
theorem c2669trr_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196863) c2669trrl c2669trrr (by decide +kernel) c2669trrl_closed c2669trrr_closed
theorem c2669tr_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c2669trl c2669trr (by decide +kernel) c2669trl_closed c2669trr_closed
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2669tl c2669tr (by decide +kernel) c2669tl_closed c2669tr_closed
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 21193477217
noncomputable def c2670tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc30f000c0c3003c03f0
noncomputable def c2670tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x337ff1c0373f103c70f10fc4ff1
noncomputable def c2670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2670tll c2670tlr
noncomputable def c2670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffc03fff3803303ffcce3038cceff343cdcf34fcd30c8fce
noncomputable def c2670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2670tl c2670tr
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2670t⟩
theorem c2670tll_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tll.values = true := by
  decide +kernel
theorem c2670tlr_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tlr.values = true := by
  decide +kernel
theorem c2670tl_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2670tll c2670tlr (by decide +kernel) c2670tll_closed c2670tlr_closed
theorem c2670tr_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tr.values = true := by
  decide +kernel
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2670tl c2670tr (by decide +kernel) c2670tl_closed c2670tr_closed
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 21321477217
noncomputable def c2671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337ff1c0373f1c3c43f13fc70313fc3ff00fc003003c30f0cfc00f1
noncomputable def c2671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff00fffce00cc0fff338c0e333bfcdcf34fcd30c8fce
noncomputable def c2671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2671tl c2671tr
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2671t⟩
theorem c2671tl_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tl.values = true := by
  decide +kernel
theorem c2671tr_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tr.values = true := by
  decide +kernel
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2671tl c2671tr (by decide +kernel) c2671tl_closed c2671tr_closed
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 21385477217
noncomputable def c2672tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c4ff0ffc03f000c00f0c3c33f0
noncomputable def c2672tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3700dc334ff1c3c43f1cfc7ff1
noncomputable def c2672tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2672tll c2672tlr
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffc03f30cfc3303fffcef338fce3038fcdff34c323338033
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2672t⟩
theorem c2672tll_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tll.values = true := by
  decide +kernel
theorem c2672tlr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tlr.values = true := by
  decide +kernel
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2672tll c2672tlr (by decide +kernel) c2672tll_closed c2672tlr_closed
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 21513477217
noncomputable def c2673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337ff1c0373f1c3c43f13fc70313fc3ff00fc003003c30f0cfc00f1
noncomputable def c2673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff00fffce00cc0fff338c0e333bfcdcf34fcd30c8fce
noncomputable def c2673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2673tl c2673tr
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2673t⟩
theorem c2673tl_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tl.values = true := by
  decide +kernel
theorem c2673tr_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tr.values = true := by
  decide +kernel
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2673tl c2673tr (by decide +kernel) c2673tl_closed c2673tr_closed
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 21577477217
noncomputable def c2674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337ff1c0373f1c3c43f13fc70313fc3ff00fc003003c30f0cfc00f1
noncomputable def c2674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff00fffce00cc0fff338c0e333bfcdcf34fcd30c8fce
noncomputable def c2674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2674tl c2674tr
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2674t⟩
theorem c2674tl_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674tl.values = true := by
  decide +kernel
theorem c2674tr_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674tr.values = true := by
  decide +kernel
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2674tl c2674tr (by decide +kernel) c2674tl_closed c2674tr_closed
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 21641477217
noncomputable def c2675tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c4fff0fffc3cff003fc0cff00ffc0f3f0f0fc033f000fc00030303c3c0f030fc3f3f0
noncomputable def c2675tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3f340fcd33f34c3cdf033403cdf0f37c00d3ffc7fff103fc433f13cfc7f3f10ffc4c0cd
noncomputable def c2675tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2675tll c2675tlr
noncomputable def c2675trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00ccffcefff380fce3cf3bf3ce0ff3bf0ce0c038f0ce303c8ffcdfff373032f03c833ce
noncomputable def c2675trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfffc3ffccffff0fff03ff30ffc0ffff03ff00ff303ff003f3cfcff3f3003fc03ff
noncomputable def c2675tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c2675trl c2675trr
noncomputable def c2675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2675tl c2675tr
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2675t⟩
theorem c2675tll_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675tll.values = true := by
  decide +kernel
theorem c2675tlr_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675tlr.values = true := by
  decide +kernel
theorem c2675tl_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2675tll c2675tlr (by decide +kernel) c2675tll_closed c2675tlr_closed
theorem c2675trl_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675trl.values = true := by
  decide +kernel
theorem c2675trr_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675trr.values = true := by
  decide +kernel
theorem c2675tr_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c2675trl c2675trr (by decide +kernel) c2675trl_closed c2675trr_closed
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2675tl c2675tr (by decide +kernel) c2675tl_closed c2675tr_closed
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 20489493217
noncomputable def c2676tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff0ccfc03ff0cfcc00f300fcc033f00ccc33c3000cc33030000c030300f0c33330
noncomputable def c2676tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c3400cd33034cff130034c30d333c4c0f1033c4cf31330c4c331003c4c3f1
noncomputable def c2676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2676tll c2676tlr
noncomputable def c2676trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc8300ecf3cb3f32cc3cb33f2cf0c8cfcdcc0c8c3cd03334cccd03f373332
noncomputable def c2676trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff303ff33cecff38ccffcc3383f0ecfc38330e0f03b3c0eccc3b3cce
noncomputable def c2676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c2676trl c2676trr
noncomputable def c2676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2676tl c2676tr
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2676t⟩
theorem c2676tll_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676tll.values = true := by
  decide +kernel
theorem c2676tlr_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676tlr.values = true := by
  decide +kernel
theorem c2676tl_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2676tll c2676tlr (by decide +kernel) c2676tll_closed c2676tlr_closed
theorem c2676trl_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676trl.values = true := by
  decide +kernel
theorem c2676trr_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676trr.values = true := by
  decide +kernel
theorem c2676tr_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c2676trl c2676trr (by decide +kernel) c2676trl_closed c2676trr_closed
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2676tl c2676tr (by decide +kernel) c2676tl_closed c2676tr_closed
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 20617509217
noncomputable def c2677tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x32cc0c80f0d000340c0d03f34cc3133cc43ff0000c033f0300c400f1
noncomputable def c2677tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333fccfff0030c0cc3303ff3ff20c03b3f32cf0c80f32ccfc83c0e
noncomputable def c2677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c2677tl c2677tr
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2677t⟩
theorem c2677tl_closed : every (GhostNGram.checkLocal c2677M c2677S 2) c2677tl.values = true := by
  decide +kernel
theorem c2677tr_closed : every (GhostNGram.checkLocal c2677M c2677S 2) c2677tr.values = true := by
  decide +kernel
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 2) c2677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c2677tl c2677tr (by decide +kernel) c2677tl_closed c2677tr_closed
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 20681509217
noncomputable def c2678tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc4ccf100fc4c0f133cc400f1033c4cc31cffc0c031ccfc0003000fc033f00ffc0c331
noncomputable def c2678tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33320f0cb3c320c0c80fcd33f37303233334cf0d30334cc0d33fc4c00d30c34c3cd
noncomputable def c2678tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2678tll c2678tlr
noncomputable def c2678trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3b330e03c38030e0f03b3c0e0cc38300eccfcb3ff2cc3c80f320fccb3f32cf3cb300e
noncomputable def c2678trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff333fcc3ff303fc0cc3003fc0cff0ff3833ceccf383cce0c33b30cecf33b3fce
noncomputable def c2678tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c2678trl c2678trr
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2678t⟩
theorem c2678tll_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tll.values = true := by
  decide +kernel
theorem c2678tlr_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tlr.values = true := by
  decide +kernel
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2678tll c2678tlr (by decide +kernel) c2678tll_closed c2678tlr_closed
theorem c2678trl_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678trl.values = true := by
  decide +kernel
theorem c2678trr_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678trr.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c2678trl c2678trr (by decide +kernel) c2678trl_closed c2678trr_closed
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 20745509217
noncomputable def c2679tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc40ff130cc4cf31003c43ff0300c403f0000c00cf00cfc0cc31
noncomputable def c2679tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330320f0c80fcd33f34303230334cccd33034c30d33c34c3cd
noncomputable def c2679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2679tll c2679tlr
noncomputable def c2679trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03830ceccfcb3ff20c03b3f32cc3c80f320cccb33320fccb3cf2
noncomputable def c2679trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffcc0ff033fcccff00cfc0f3f0cf383fce0330c00ff
noncomputable def c2679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c2679trl c2679trr
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2679t⟩
theorem c2679tll_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tll.values = true := by
  decide +kernel
theorem c2679tlr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tlr.values = true := by
  decide +kernel
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2679tll c2679tlr (by decide +kernel) c2679tll_closed c2679tlr_closed
theorem c2679trl_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679trl.values = true := by
  decide +kernel
theorem c2679trr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679trr.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c2679trl c2679trr (by decide +kernel) c2679trl_closed c2679trr_closed
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 20873509217
noncomputable def c2680tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf1303c40cf133cc4cc3130cc400f1cffc333f00ffc003f0000c003300cfc0c031
noncomputable def c2680tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c83c3233f34c3cd03f34303230334c30d33c34c00d03fc4cff133034cccd
noncomputable def c2680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2680tll c2680tlr
noncomputable def c2680trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330ecf038330ecc03b3ff20c0383c0ecf3cb3f32cc3c80f320cccb33320fccb33f2
noncomputable def c2680trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff033fc00ff303fcccffcff3b33ce0ff3b3ccecfc3b30ce0cf380cc3
noncomputable def c2680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2680trl c2680trr
noncomputable def c2680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2680tl c2680tr
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2680t⟩
theorem c2680tll_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680tll.values = true := by
  decide +kernel
theorem c2680tlr_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680tlr.values = true := by
  decide +kernel
theorem c2680tl_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2680tll c2680tlr (by decide +kernel) c2680tll_closed c2680tlr_closed
theorem c2680trl_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680trl.values = true := by
  decide +kernel
theorem c2680trr_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680trr.values = true := by
  decide +kernel
theorem c2680tr_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2680trl c2680trr (by decide +kernel) c2680trl_closed c2680trr_closed
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2680tl c2680tr (by decide +kernel) c2680tl_closed c2680tr_closed
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 20937509217
noncomputable def c2681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcd33f34cccd03fc4c0cd30f34c03100cc433f0000c003f003fc000f1
noncomputable def c2681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fc03ff0ff380cc3303fc3cf20c0383f320ccc80f320c3c833ce
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2681t⟩
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681tl.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681tr.values = true := by
  decide +kernel
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 21001509217
noncomputable def c2682t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3303fc033203cc8300e003c40fcd000c033f0300c73032
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2682t⟩
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 2) c2682t.values = true := by
  decide +kernel
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 21065509217
noncomputable def c2683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccb3f32cf0c80fcdcc0cb333233cc4cc3130cc43ff0000c033f0300c400f1
noncomputable def c2683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc0ff00c0c0cc3333fc3c0e0000f3ff2cf3cb33f20c0380c03
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2683t⟩
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683tl.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683tr.values = true := by
  decide +kernel
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 21257509217
noncomputable def c2684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f34c3cd03f34c0cd0cc343f0d3333400f100cc40f3103fc0003000fc033f0300c40ff1
noncomputable def c2684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffc0cff00ffc0cf30cf383fce303fc300e0cfc83ff20c3c8333203cc83f320f3c80c0e
noncomputable def c2684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2684tl c2684tr
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2684t⟩
theorem c2684tl_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684tl.values = true := by
  decide +kernel
theorem c2684tr_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684tr.values = true := by
  decide +kernel
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2684tl c2684tr (by decide +kernel) c2684tl_closed c2684tr_closed
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 21321509217
noncomputable def c2685tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c4c3f1003c4c33133cc4c0f1300c43ff0cffc033f0000c003f0ccfc0cc31
noncomputable def c2685tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cb3c320c0c80fcd33f37303233334cf0d30334cc0d33fc4c00d30c34c3cd
noncomputable def c2685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2685tll c2685tlr
noncomputable def c2685trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3b330e0f038300ecc03b3c0eccfcb30f2cf3c83f32cccc80f32cfccb3ff2
noncomputable def c2685trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff033fc00ff303fcccffcff3b33ce0ff3b3ccecfc3b30ce0cf380cf3
noncomputable def c2685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2685trl c2685trr
noncomputable def c2685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2685tl c2685tr
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2685t⟩
theorem c2685tll_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tll.values = true := by
  decide +kernel
theorem c2685tlr_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tlr.values = true := by
  decide +kernel
theorem c2685tl_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2685tll c2685tlr (by decide +kernel) c2685tll_closed c2685tlr_closed
theorem c2685trl_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685trl.values = true := by
  decide +kernel
theorem c2685trr_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685trr.values = true := by
  decide +kernel
theorem c2685tr_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2685trl c2685trr (by decide +kernel) c2685trl_closed c2685trr_closed
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2685tl c2685tr (by decide +kernel) c2685tl_closed c2685tr_closed
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 21513509217
noncomputable def c2686tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f34c0cd33334c3cd300c400f1000c003f00cfc00ff1
noncomputable def c2686tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc3fce033ccc0ff0fcc8300ecc0c8333203cc833ce
noncomputable def c2686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2686tl c2686tr
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2686t⟩
theorem c2686tl_closed : every (GhostNGram.checkLocal c2686M c2686S 2) c2686tl.values = true := by
  decide +kernel
theorem c2686tr_closed : every (GhostNGram.checkLocal c2686M c2686S 2) c2686tr.values = true := by
  decide +kernel
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 2) c2686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2686tl c2686tr (by decide +kernel) c2686tl_closed c2686tr_closed
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 21577509217
noncomputable def c2687tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f103fc4c33133cc400f10ffc0c031000c003f00cfc0cc31
noncomputable def c2687tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330320f0c80fcd33f34303230334cccd33034c30d33c34c3cd
noncomputable def c2687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2687tll c2687tlr
noncomputable def c2687trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0f03b3cf2ccfcb3ff20fccb3f320cccb333203ccb30f2
noncomputable def c2687trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc0cff333fcc3ff033cc00ff0f33833ce0ff38c0ff
noncomputable def c2687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2687trl c2687trr
noncomputable def c2687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2687tl c2687tr
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2687t⟩
theorem c2687tll_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687tll.values = true := by
  decide +kernel
theorem c2687tlr_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687tlr.values = true := by
  decide +kernel
theorem c2687tl_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2687tll c2687tlr (by decide +kernel) c2687tll_closed c2687tlr_closed
theorem c2687trl_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687trl.values = true := by
  decide +kernel
theorem c2687trr_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687trr.values = true := by
  decide +kernel
theorem c2687tr_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2687trl c2687trr (by decide +kernel) c2687trl_closed c2687trr_closed
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2687tl c2687tr (by decide +kernel) c2687tl_closed c2687tr_closed
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 21641509217
noncomputable def c2688t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3303fc300e00fc80ff2033cc0fcdcc0c8c031000c033f0003c40f32
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2688t⟩
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688t.values = true := by
  decide +kernel
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 21705509217
noncomputable def c2689t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc0ff0c0380cf300fcc0fcdcc0c8c031000c033f0003c40f32
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2689t⟩
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689t.values = true := by
  decide +kernel
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 20617517217
noncomputable def c2690tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0c80fcd33f34c0cd33fc4c00d30f34c3f1303c403f1300c400300cfc333f0003c40ff1
noncomputable def c2690tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff0fc0f3f03ccc0f30030cc0c0f03cff3b33ce0ff3b30cecc03830ce0cf383003
noncomputable def c2690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2690tl c2690tr
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2690t⟩
theorem c2690tl_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690tl.values = true := by
  decide +kernel
theorem c2690tr_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690tr.values = true := by
  decide +kernel
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2690tl c2690tr (by decide +kernel) c2690tl_closed c2690tr_closed
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
