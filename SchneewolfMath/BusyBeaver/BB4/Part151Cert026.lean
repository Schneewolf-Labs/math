import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c2621M : Machine 4 := unpackMachine4 16651676677
noncomputable def c2621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c3030f3c31
noncomputable def c2621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffccef0cb00e33383ff
noncomputable def c2621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2621tl c2621tr
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2621t⟩
theorem c2621tl_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tl.values = true := by
  decide +kernel
theorem c2621tr_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tr.values = true := by
  decide +kernel
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2621tl c2621tr (by decide +kernel) c2621tl_closed c2621tr_closed
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 16654876677
noncomputable def c2622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7c3100c3c3030f00f1
noncomputable def c2622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff03ff0c8ccef3383ff
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2622t⟩
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tl.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tr.values = true := by
  decide +kernel
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 16661276677
noncomputable def c2623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7f3cf0c40f1f0f033c00c3c3030f0f3c
noncomputable def c2623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff038ccef0c8cf2f3cbcce
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2623t⟩
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tl.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tr.values = true := by
  decide +kernel
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 16667676677
noncomputable def c2624tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c2624tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3dfcf4cfd03c7cf1f0c4f31fcc7ff1
noncomputable def c2624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2624tll c2624tlr
noncomputable def c2624trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3800e303bc0efccbcf2fff4032f0cbff2
noncomputable def c2624trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3f3bfcefc38ccef338cff
noncomputable def c2624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2624trl c2624trr
noncomputable def c2624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2624tl c2624tr
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2624t⟩
theorem c2624tll_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tll.values = true := by
  decide +kernel
theorem c2624tlr_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tlr.values = true := by
  decide +kernel
theorem c2624tl_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2624tll c2624tlr (by decide +kernel) c2624tll_closed c2624tlr_closed
theorem c2624trl_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624trl.values = true := by
  decide +kernel
theorem c2624trr_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624trr.values = true := by
  decide +kernel
theorem c2624tr_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2624trl c2624trr (by decide +kernel) c2624trl_closed c2624trr_closed
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2624tl c2624tr (by decide +kernel) c2624tl_closed c2624tr_closed
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 16670876677
noncomputable def c2625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cbc0ef3f7c3233c80f1f0f4c3c00c3c30f0c4cfd
noncomputable def c2625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0cfcf3ff338c3ff0fff3f
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2625t⟩
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tl.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tr.values = true := by
  decide +kernel
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 16677276677
noncomputable def c2626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fbc3233f83ff33f7c3103c4c3c00c3c30f0f3cfd
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2626t⟩
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  decide +kernel
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 16680476677
noncomputable def c2627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c3030f00f1
noncomputable def c2627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c2627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2627tl c2627tr
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2627t⟩
theorem c2627tl_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tl.values = true := by
  decide +kernel
theorem c2627tr_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tr.values = true := by
  decide +kernel
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2627tl c2627tr (by decide +kernel) c2627tl_closed c2627tr_closed
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 16683676677
noncomputable def c2628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fbc3e33f83fff3f40f133f4c3c00c3c30f0c7c32
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2628t⟩
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  decide +kernel
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 16686876677
noncomputable def c2629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fccfef3f83fff3f40f133f4c3c00c3c30f0c7c32
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2629t⟩
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  decide +kernel
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 16693276677
noncomputable def c2630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfef3f7c32f3f80f1fff3c310ff0030f0c0c3c3ff0cfd
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2630t⟩
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  decide +kernel
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 16699676677
noncomputable def c2631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd3ff7c3100c3c3030f00f1
noncomputable def c2631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcffe33fbcfe0ffbffe
noncomputable def c2631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2631tl c2631tr
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2631t⟩
theorem c2631tl_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tl.values = true := by
  decide +kernel
theorem c2631tr_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tr.values = true := by
  decide +kernel
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2631tl c2631tr (by decide +kernel) c2631tl_closed c2631tr_closed
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 16702876677
noncomputable def c2632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfef0c8cfe0ffc0f133f4c3c00c3c30f0c7cfd
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2632t⟩
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  decide +kernel
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 17986076677
noncomputable def c2633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c4c3c00c3030f0c3c3c
noncomputable def c2633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff3f7c32f00ccff
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2633t⟩
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tl.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tr.values = true := by
  decide +kernel
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 18050076677
noncomputable def c2634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3c40fdc3f7031f0c7c3000c0c3030f00f1
noncomputable def c2634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffffc3f0ff3c3f00c3c33f0ccff
noncomputable def c2634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2634tl c2634tr
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2634t⟩
theorem c2634tl_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tl.values = true := by
  decide +kernel
theorem c2634tr_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tr.values = true := by
  decide +kernel
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2634tl c2634tr (by decide +kernel) c2634tl_closed c2634tr_closed
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 18114076677
noncomputable def c2635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c3030f3c31
noncomputable def c2635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0cbc03f0ffcff
noncomputable def c2635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2635tl c2635tr
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2635t⟩
theorem c2635tl_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tl.values = true := by
  decide +kernel
theorem c2635tr_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tr.values = true := by
  decide +kernel
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2635tl c2635tr (by decide +kernel) c2635tl_closed c2635tr_closed
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 18306076677
noncomputable def c2636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff00fc3ff3ffcfd03c4cfdf0f0030f0c0c3cf0c7c32
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2636t⟩
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  decide +kernel
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 18626076677
noncomputable def c2637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff3f40f133f4c3c00c3c30f0c7c32
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2637t⟩
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  decide +kernel
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 18690076677
noncomputable def c2638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff3f40f133f4c3c00c3c30f0c7c32
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2638t⟩
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  decide +kernel
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 18754076677
noncomputable def c2639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff3f40f133f4c3c00c3c30f0c7c32
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2639t⟩
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  decide +kernel
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 19010076677
noncomputable def c2640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff3f40f133f4c3c00c3c30f0c7c32
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2640t⟩
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  decide +kernel
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 20485276677
noncomputable def c2641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0313fff3fffc0fff0cffcf3ff33ffcf03f0f03c303f3f030000c0c0300c0f00ffc
noncomputable def c2641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ffccffcf3fffcf3b33ce3cf3833ffcc038f032fc0c8f0fd0c3c730f1fc3f433ce
noncomputable def c2641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2641tl c2641tr
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2641t⟩
theorem c2641tl_closed : every (GhostNGram.checkLocal c2641M c2641S 2) c2641tl.values = true := by
  decide +kernel
theorem c2641tr_closed : every (GhostNGram.checkLocal c2641M c2641S 2) c2641tr.values = true := by
  decide +kernel
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 2) c2641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2641tl c2641tr (by decide +kernel) c2641tl_closed c2641tr_closed
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 20491676677
noncomputable def c2642tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32812a4e000de54a9380002814e2e37cd351b8b8df34d4828e0000a040028df36a44e2037ceaa14728000180000000006012728000180000a0001231b880df3aa8
noncomputable def c2642tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15201be67f105006f99f2b70000e0fb174806fc4e015a01bf139388000050e6e2000014380548000382ba70f9d6f04adc3e75bc1c4140000e0ae9c000383e
noncomputable def c2642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2242912466837) c2642tl c2642tr
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1be601bc0018000), (unpackWindows 14 3 5 0xadc5d386e2e9c5db882710015b882b17480a9828e549c0028000), c2642t⟩
theorem c2642tl_closed : every (GhostNGram.checkLocal c2642M c2642S 2) c2642tl.values = true := by
  decide +kernel
theorem c2642tr_closed : every (GhostNGram.checkLocal c2642M c2642S 2) c2642tr.values = true := by
  decide +kernel
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 2) c2642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2242912466837) c2642tl c2642tr (by decide +kernel) c2642tl_closed c2642tr_closed
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 20494876677
noncomputable def c2643tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000d88ca040558073be001533bcef80a938000281000a0001230002ddb148c000000006012728000180000176c46000028df55a4
noncomputable def c2643tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2af0000e6fc054806fa9f2a7039de6dca9c5e779b701533bb7118055806fc56000b79dda940028e776ad01520000e080004eed897
noncomputable def c2643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726789011349) c2643tl c2643tr
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5e771cef3bcc039ddb100df3bb40018000), (unpackWindows 5 3 5 0xab0152549c0028000), c2643t⟩
theorem c2643tl_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643tl.values = true := by
  decide +kernel
theorem c2643tr_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643tr.values = true := by
  decide +kernel
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726789011349) c2643tl c2643tr (by decide +kernel) c2643tl_closed c2643tr_closed
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 20501276677
noncomputable def c2644tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf033c3cf0c3c00c3c300fc3c3c
noncomputable def c2644tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f1f0f7c310ff0ffcfff00f1
noncomputable def c2644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2644tll c2644tlr
noncomputable def c2644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff3f3bfcef3fccceffcbc0ef3cbffdf0c8cf23fcbcce
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2644t⟩
theorem c2644tll_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tll.values = true := by
  decide +kernel
theorem c2644tlr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tlr.values = true := by
  decide +kernel
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2644tll c2644tlr (by decide +kernel) c2644tll_closed c2644tlr_closed
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tr.values = true := by
  decide +kernel
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 20504476677
noncomputable def c2645tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3623281000a37cd690a9380002810000000ca04002800048c000000006012728000180000146c4600002d1b148c
noncomputable def c2645tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x54806f99f015601be938000368d8970000fa3625c054b68da46000b46d1a940028df46ad01520000e08054be8da46
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726789011349) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1be946d28d8806f7d1ada340018000), (unpackWindows 4 3 5 0x152549c0028000), c2645t⟩
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tl.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tr.values = true := by
  decide +kernel
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726789011349) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 20507676677
noncomputable def c2646tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfcf0f0f3cfcf03f0ffc3f3000c3c30f3c0c3c
noncomputable def c2646tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1f0f40f1f3c43f1f0c4f313ff3ffc30c7f31
noncomputable def c2646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2646tll c2646tlr
noncomputable def c2646trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0ef3cbff20038032f0c8ffd33f7cfdfff7f32
noncomputable def c2646trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff338fce3c3bf0e333bfce
noncomputable def c2646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2646trl c2646trr
noncomputable def c2646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2646tl c2646tr
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2646t⟩
theorem c2646tll_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tll.values = true := by
  decide +kernel
theorem c2646tlr_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tlr.values = true := by
  decide +kernel
theorem c2646tl_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2646tll c2646tlr (by decide +kernel) c2646tll_closed c2646tlr_closed
theorem c2646trl_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646trl.values = true := by
  decide +kernel
theorem c2646trr_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646trr.values = true := by
  decide +kernel
theorem c2646tr_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2646trl c2646trr (by decide +kernel) c2646trl_closed c2646trr_closed
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2646tl c2646tr (by decide +kernel) c2646tl_closed c2646tr_closed
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 20510876677
noncomputable def c2647tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc33f0f3c30f3c3cfcf3cf00fc3f3000c3c3003c3ff0
noncomputable def c2647tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf4cfd0fc7ff1f0f7f3103c7ffc0ff0ffcf0c7cf1
noncomputable def c2647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2647tll c2647tlr
noncomputable def c2647trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333bccef038f0efc3bcf2ffcbc323ff7ffdfcc8c0e
noncomputable def c2647trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc33f3cfcc3fff3803ff0fff3f
noncomputable def c2647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2647trl c2647trr
noncomputable def c2647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2647tl c2647tr
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2647t⟩
theorem c2647tll_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tll.values = true := by
  decide +kernel
theorem c2647tlr_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tlr.values = true := by
  decide +kernel
theorem c2647tl_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2647tll c2647tlr (by decide +kernel) c2647tll_closed c2647tlr_closed
theorem c2647trl_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647trl.values = true := by
  decide +kernel
theorem c2647trr_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647trr.values = true := by
  decide +kernel
theorem c2647tr_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2647trl c2647trr (by decide +kernel) c2647trl_closed c2647trr_closed
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2647tl c2647tr (by decide +kernel) c2647tl_closed c2647tr_closed
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 20517276677
noncomputable def c2648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c40f10ff0ffcfff3c3c33f03f000c3c3030f3cfc
noncomputable def c2648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0f8cfe33f7cfdf0cbcfe
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2648t⟩
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tl.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tr.values = true := by
  decide +kernel
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 20520476677
noncomputable def c2649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f40f1fff3c310fc4cfc0ff03f000c3c3030f0ffc
noncomputable def c2649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffcfe3ffbc3efff7c3233fbffe
noncomputable def c2649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2649tl c2649tr
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2649t⟩
theorem c2649tl_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tl.values = true := by
  decide +kernel
theorem c2649tr_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tr.values = true := by
  decide +kernel
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2649tl c2649tr (by decide +kernel) c2649tl_closed c2649tr_closed
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 20523676677
noncomputable def c2650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff3c3130f0cfc00c3c300fc03fc
noncomputable def c2650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33fbcfef3f7c32f0f8ffe
noncomputable def c2650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2650tl c2650tr
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2650t⟩
theorem c2650tl_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tl.values = true := by
  decide +kernel
theorem c2650tr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tr.values = true := by
  decide +kernel
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2650tl c2650tr (by decide +kernel) c2650tl_closed c2650tr_closed
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 20533276677
noncomputable def c2651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c43fc3ff3ffc30f0cfc00c3c300fc3cfc
noncomputable def c2651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0f8cfe33f7cfdf0cbcfe
noncomputable def c2651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2651tl c2651tr
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2651t⟩
theorem c2651tl_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tl.values = true := by
  decide +kernel
theorem c2651tr_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tr.values = true := by
  decide +kernel
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2651tl c2651tr (by decide +kernel) c2651tl_closed c2651tr_closed
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 20536476677
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3623281000a37cd690a9380002810000000ca04002800048c000000006012728000180000156c4600002d5b148c
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x54806f99f015601beb3800036ad8970000fab625c054b6adac6000b56d5a940028df56ad01520000e08054beadac6
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726789011349) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1beb56d6ad8806f7d5adab40018000), (unpackWindows 4 3 5 0x152549c0028000), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726789011349) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 20539676677
noncomputable def c2653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfdfff3c3103c4cfc0ff03f000c3c3030f0ffc
noncomputable def c2653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3ffbffe0ffccfef3f83f23ff7c32f0f83fe
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2653t⟩
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tl.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tr.values = true := by
  decide +kernel
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 20542876677
noncomputable def c2654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfdfff3c3103c4cfc0ff03f000c3c3030f0ffc
noncomputable def c2654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff3f8ffef0cbc3e33fbffe
noncomputable def c2654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2654tl c2654tr
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2654t⟩
theorem c2654tl_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654tl.values = true := by
  decide +kernel
theorem c2654tr_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654tr.values = true := by
  decide +kernel
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2654tl c2654tr (by decide +kernel) c2654tl_closed c2654tr_closed
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 21771676677
noncomputable def c2655tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb990df5ba9928e000de540028df56a5000156c4a064a380002810000000ca04a938003795d4ae01bf350002beadcc4ccae01bf3514728000180000000006012728000180000a0001230a938000281
noncomputable def c2655tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcc9401bea7f525006fa9f0000fab625f32d000393e2e6401bf558054806fa9f017237d64daf99000050e96a4000143b325000038296a437d6ea40548000382d4940000e0a57c800393e
noncomputable def c2655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3270900669353) c2655tl c2655tr
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdf500defab40018000), (unpackWindows 15 3 5 0x1996a57c80b9d4af995e5a95f322e65a92b32500a9928e549c0028000), c2655t⟩
theorem c2655tl_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tl.values = true := by
  decide +kernel
theorem c2655tr_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tr.values = true := by
  decide +kernel
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3270900669353) c2655tl c2655tr (by decide +kernel) c2655tl_closed c2655tr_closed
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 21774876677
noncomputable def c2656tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f938000281be6e01bf3b0a938000281be6efab73b2f9bb62dcec2e6efab73b0b9b806fcec000afab7312f9b8000cac000ad8b73132728000180000000006012728000180000a0001230b9bb62dcec
noncomputable def c2656tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb16c5b94b9bc5b16e5017237eef2405cd5bbbc9cdf356eef2737c8dfbbc9017316eef240028df56a5cdf2002ef24a938003795000116c4a0400055b1281be4e000de5737cc5bbbc9
noncomputable def c2656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2656tll c2656tlr
noncomputable def c2656trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcdf237d64db37c800393ecdf356c64db37cc5b1936017356c64d805c8df5936cdf20000e0af9b8df56e501520000e0af9bd5b16e5000b56c5b94b9bd5b16e52e6e37d5b9405cc5b1936
noncomputable def c2656trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x172fab637f37cbead8df0172d8b637cb99006fdd7be6401bf75f37cb62d8df2e64fab771cb99362ddc7be64d8b771c054806fa9f0000d8b625c0003ead897cdf201bea7ef993eaddc7
noncomputable def c2656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3270886032783) c2656trl c2656trr
noncomputable def c2656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271630198501) c2656tl c2656tr
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1beb56c62d8806f7d5ad8b40018000), (unpackWindows 9 3 5 0x66f901737cdcb9b80a9be4e549c0028000), c2656t⟩
theorem c2656tll_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656tll.values = true := by
  decide +kernel
theorem c2656tlr_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656tlr.values = true := by
  decide +kernel
theorem c2656tl_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2656tll c2656tlr (by decide +kernel) c2656tll_closed c2656tlr_closed
theorem c2656trl_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656trl.values = true := by
  decide +kernel
theorem c2656trr_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656trr.values = true := by
  decide +kernel
theorem c2656tr_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3270886032783) c2656trl c2656trr (by decide +kernel) c2656trl_closed c2656trr_closed
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271630198501) c2656tl c2656tr (by decide +kernel) c2656tl_closed c2656tr_closed
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 21781276677
noncomputable def c2657tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xabb806fdd5000afdd5ab4002ef756ad2a4e000de540000003281000156c4a040028df56a5000bbac9790002eeadcc4000afac9790002800048c000000006012728000180000afab7310a938000281
noncomputable def c2657tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55ef7badf015637eeb7c055bf7badf0001bab625c055ef75bca0000fab625c054806fa9f015637d6f2805cbf759360173bdd64d805480003822aeefdef754abbef7bdd5017237d64d8055bf75bca
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737541078485) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdedfbd8dfbdeeafdd46fa806fdd5afab40018000), (unpackWindows 5 3 5 0xab0152549c0028000), c2657t⟩
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657tl.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657tr.values = true := by
  decide +kernel
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737541078485) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 21784476677
noncomputable def c2658tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a4e000da540028db35a50000000ca04000416f281000135bca04002ce0babc000ad9aeaf0002800048c000000006012728000180000b082eaf0a938000281
noncomputable def c2658tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x366b797015201b667c05a8db382e0001082de5c0004e0b797016b08420b805ace1082e000b3841754002b6705d501520000e0805ab67082e
noncomputable def c2658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740361685) c2658tl c2658tr
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x6d9b6709c210840036b66b9c17082c0018000), (unpackWindows 4 3 5 0x152549c0028000), c2658t⟩
theorem c2658tl_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658tl.values = true := by
  decide +kernel
theorem c2658tr_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658tr.values = true := by
  decide +kernel
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740361685) c2658tl c2658tr (by decide +kernel) c2658tl_closed c2658tr_closed
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 21787676677
noncomputable def c2659tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa37dd694003de8cdc1000197dca040000003281000175cca04a938003795000b4cbfb7007dd334cb0000afbafb30002800048c00000000601272800018001f6fbd32c0a938000281
noncomputable def c2659tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15201bee7c000532fb9f000b4cd19d805ee699a3e000afbd19d80003eeb997017a37de8b80005e8c81600019a320580548000382000f7a65fb4003e6997ed00014640e0805ede99a3e
noncomputable def c2659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047055809) c2659tl c2659tr
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xcd337a646fbd3347de94cbc037e68cbd18fbac0018000), (unpackWindows 5 3 5 0xa92a4e001c0028000), c2659t⟩
theorem c2659tl_closed : every (GhostNGram.checkLocal c2659M c2659S 2) c2659tl.values = true := by
  decide +kernel
theorem c2659tr_closed : every (GhostNGram.checkLocal c2659M c2659S 2) c2659tr.values = true := by
  decide +kernel
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 2) c2659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047055809) c2659tl c2659tr (by decide +kernel) c2659tl_closed c2659tr_closed
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 21797276677
noncomputable def c2660tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2378b66bbd42de2baaef50b78806dbcc8de201b6f30b78b66bbd48de20001230002b66bbbc000000006012728000180000a0001230002aeabbbc
noncomputable def c2660tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8de236cd6962938003695000a36cd694b788db35a5000135bca04000556f2812a4e0000a0629380002810000000ca04a938003695
noncomputable def c2660tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437577096148) c2660tll c2660tlr
noncomputable def c2660trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5bcd758aebc6f35d62baf148000382016e36ce2baf1b8db38ae2de355d5776378d5755dd2de335d5776378cd755dd000b55d57740548000382
noncomputable def c2660trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbc6ebaaeb1c05bb66bac7bc6ed9aeb1c05baeabac70000baade5c054806d99fbc6f55d62baf1b80038b60000d9ade5ef14806d99f
noncomputable def c2660tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24651454638) c2660trl c2660trr
noncomputable def c2660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752309725) c2660tl c2660tr
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xaaeb35d46d9806d5d56d9ac0018000), (unpackWindows 10 3 5 0x2f1b80b78de25bc6f1480a98a4e549c0028000), c2660t⟩
theorem c2660tll_closed : every (GhostNGram.checkLocal c2660M c2660S 2) c2660tll.values = true := by
  decide +kernel
theorem c2660tlr_closed : every (GhostNGram.checkLocal c2660M c2660S 2) c2660tlr.values = true := by
  decide +kernel
theorem c2660tl_closed : every (GhostNGram.checkLocal c2660M c2660S 2) c2660tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437577096148) c2660tll c2660tlr (by decide +kernel) c2660tll_closed c2660tlr_closed
theorem c2660trl_closed : every (GhostNGram.checkLocal c2660M c2660S 2) c2660trl.values = true := by
  decide +kernel
theorem c2660trr_closed : every (GhostNGram.checkLocal c2660M c2660S 2) c2660trr.values = true := by
  decide +kernel
theorem c2660tr_closed : every (GhostNGram.checkLocal c2660M c2660S 2) c2660tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24651454638) c2660trl c2660trr (by decide +kernel) c2660trl_closed c2660trr_closed
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 2) c2660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752309725) c2660tl c2660tr (by decide +kernel) c2660tl_closed c2660tr_closed
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 21800476677
noncomputable def c2661tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb78806dccd2de236e7354a938003695000135bca04000556f281000a36cd694002e6abbbc2a4e0000a04002800048c000000006012728000180000ad9aeef00000003281
noncomputable def c2661tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5bb739ac7016f9ce6b1c054806d99f0000d9ade5c00066ab797016e36e6b1c05b8db38ae016edcd62b8002e7355dd2de39ce7354002b7355dd01520000e0805be7358ae
noncomputable def c2661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788318624981) c2661tl c2661tr
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19ce5b9c8db9ce6adcd46d9806dcd56d9ac0018000), (unpackWindows 5 3 5 0xb70152549c0028000), c2661t⟩
theorem c2661tl_closed : every (GhostNGram.checkLocal c2661M c2661S 2) c2661tl.values = true := by
  decide +kernel
theorem c2661tr_closed : every (GhostNGram.checkLocal c2661M c2661S 2) c2661tr.values = true := by
  decide +kernel
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 2) c2661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788318624981) c2661tl c2661tr (by decide +kernel) c2661tl_closed c2661tr_closed
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 21803676677
noncomputable def c2662tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x196c4a04a9380037959ace0000a040000003281000156c4a04002beaddc4000b7cb77116728000180000000006012728000180000a0001230a938000281
noncomputable def c2662tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x27d9800058e017637d66da7d9e6f9bf501520000e0bb3580003822ee75be6fd67d9d6f9bf5000a37d5a967d98df5bad000b9be5bb4bb9e6f9bf5
noncomputable def c2662tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2659524294549) c2662tll c2662tlr
noncomputable def c2662trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xecfb9be6778bb9beb7ee6dcfb5be677bb3ed6f99dedcfb9be677a7d9806fed6dcfa37d677bb3e80039be01779be66db73e80039be2ee601bfb5bb3e8df59de
noncomputable def c2662trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x373edf37ccfecfb7cdf33f73ebeb7ccfecfafadf33c05ddf37ccf00017cb625c054806fa9f2ee77cdfb9a7d9df37ee60000fab625fb35806fa9f
noncomputable def c2662tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2738510069478) c2662trl c2662trr
noncomputable def c2662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25189915062) c2662tl c2662tr
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x337cd6f9be6efadc6fa806fbe5afab40018000), (unpackWindows 11 3 5 0x1d9f773e80bb9f665dcfb3580a99ace549c0028000), c2662t⟩
theorem c2662tll_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tll.values = true := by
  decide +kernel
theorem c2662tlr_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tlr.values = true := by
  decide +kernel
theorem c2662tl_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2659524294549) c2662tll c2662tlr (by decide +kernel) c2662tll_closed c2662tlr_closed
theorem c2662trl_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662trl.values = true := by
  decide +kernel
theorem c2662trr_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662trr.values = true := by
  decide +kernel
theorem c2662tr_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2738510069478) c2662trl c2662trr (by decide +kernel) c2662trl_closed c2662trr_closed
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25189915062) c2662tl c2662tr (by decide +kernel) c2662tl_closed c2662tr_closed
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 21813276677
noncomputable def c2663tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04002beb35e42a4e0000a04002beb75ac000000006012728000180000a0001230002beadcc4
noncomputable def c2663tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15201bea7c0558df5bde0000fab625c05c8df59b62a4e000de540028df56a501520000e080558df5bce
noncomputable def c2663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89854593) c2663tl c2663tr
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdf500defab40018000), (unpackWindows 4 3 5 0x152549c0028000), c2663t⟩
theorem c2663tl_closed : every (GhostNGram.checkLocal c2663M c2663S 2) c2663tl.values = true := by
  decide +kernel
theorem c2663tr_closed : every (GhostNGram.checkLocal c2663M c2663S 2) c2663tr.values = true := by
  decide +kernel
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 2) c2663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89854593) c2663tl c2663tr (by decide +kernel) c2663tl_closed c2663tr_closed
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 21816476677
noncomputable def c2664tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a4e000da540028db35a50000000ca04000456f281000135bca04002ce2babc000ad9aeaf0002800048c000000006012728000180000b18aeaf0a938000281
noncomputable def c2664tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x366b797015201b667c05a8db38ae000118ade5c0004e2b797016b18c62b805ace318ae000b38c5754002b6715d501520000e0805ab6718ae
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744691157) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x6d9b6719c6318c4036b66b9c5718ac0018000), (unpackWindows 4 3 5 0x152549c0028000), c2664t⟩
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664tl.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664tr.values = true := by
  decide +kernel
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744691157) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 21819676677
noncomputable def c2665tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa37dd694003b6adcc5000175cca0400037372812a4e000de54002d5b9ddc2a4e0000a04002800048c000000006012728000180000afbaf7300000003281
noncomputable def c2665tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15201bee7c00055b9b9f000b56d5bb8002bef56ee0000fbae65c05d8df7aae0176dab6b9800036ad89601520000e0800055b138200017ab625805ddeadae6
noncomputable def c2665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038802117) c2665tl c2665tr
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2adc8df77deb56d4037dead6d5afbac0018000), (unpackWindows 4 3 5 0x152549c0028000), c2665t⟩
theorem c2665tl_closed : every (GhostNGram.checkLocal c2665M c2665S 2) c2665tl.values = true := by
  decide +kernel
theorem c2665tr_closed : every (GhostNGram.checkLocal c2665M c2665S 2) c2665tr.values = true := by
  decide +kernel
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 2) c2665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038802117) c2665tl c2665tr (by decide +kernel) c2665tl_closed c2665tr_closed
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 23045276677
noncomputable def c2666tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f3c3c03f303c00c3030f0c0c3c
noncomputable def c2666tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7cf133f70f1cff3c3103c4cf1
noncomputable def c2666tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2666tll c2666tlr
noncomputable def c2666trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3038ff2ffc83f2fff4c32f0cb3f2
noncomputable def c2666trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3ffffce0f3b3ce3f383ff
noncomputable def c2666tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2666trl c2666trr
noncomputable def c2666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2666tl c2666tr
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2666t⟩
theorem c2666tll_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tll.values = true := by
  decide +kernel
theorem c2666tlr_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tlr.values = true := by
  decide +kernel
theorem c2666tl_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2666tll c2666tlr (by decide +kernel) c2666tll_closed c2666tlr_closed
theorem c2666trl_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666trl.values = true := by
  decide +kernel
theorem c2666trr_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666trr.values = true := by
  decide +kernel
theorem c2666tr_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2666trl c2666trr (by decide +kernel) c2666trl_closed c2666trr_closed
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2666tl c2666tr (by decide +kernel) c2666tl_closed c2666tr_closed
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 23051676677
noncomputable def c2667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c83f2fff7cfd3ff4032c3c7c3103c4c3c00c3c3030c4cfd
noncomputable def c2667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff3f3bfcecfff0ce0f3800e3fcbff2033b3ce
noncomputable def c2667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2667tl c2667tr
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2667t⟩
theorem c2667tl_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tl.values = true := by
  decide +kernel
theorem c2667tr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tr.values = true := by
  decide +kernel
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2667tl c2667tr (by decide +kernel) c2667tl_closed c2667tr_closed
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 23054876677
noncomputable def c2668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fcbcfd3ff7ffdf0c40f100c3c3030f0cfd
noncomputable def c2668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffff380ffffc83ce3f3b0ff
noncomputable def c2668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2668tl c2668tr
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2668t⟩
theorem c2668tl_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tl.values = true := by
  decide +kernel
theorem c2668tr_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tr.values = true := by
  decide +kernel
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2668tl c2668tr (by decide +kernel) c2668tl_closed c2668tr_closed
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 23061276677
noncomputable def c2669tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c2669tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ff1f0f7f3dfcc40f1f3f3ffcf0c7cf1
noncomputable def c2669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2669tll c2669tlr
noncomputable def c2669trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0383f23fcbff2fcc8cf23ff7ffdf0cbcf2
noncomputable def c2669trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffffcef3383ce3f38cff
noncomputable def c2669tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2669trl c2669trr
noncomputable def c2669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2669tl c2669tr
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2669t⟩
theorem c2669tll_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tll.values = true := by
  decide +kernel
theorem c2669tlr_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tlr.values = true := by
  decide +kernel
theorem c2669tl_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2669tll c2669tlr (by decide +kernel) c2669tll_closed c2669tlr_closed
theorem c2669trl_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669trl.values = true := by
  decide +kernel
theorem c2669trr_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669trr.values = true := by
  decide +kernel
theorem c2669tr_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2669trl c2669trr (by decide +kernel) c2669trl_closed c2669trr_closed
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2669tl c2669tr (by decide +kernel) c2669tl_closed c2669tr_closed
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 23067676677
noncomputable def c2670tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c2670tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ff1f0f7f3d33c7cf13cc7f3103c4ff1
noncomputable def c2670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2670tll c2670tlr
noncomputable def c2670trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef0383f2ffc800e0ccbf32fff4032f0cbcf2
noncomputable def c2670trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0f38fce3c3bf0ef33bfce
noncomputable def c2670tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2670trl c2670trr
noncomputable def c2670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2670tl c2670tr
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2670t⟩
theorem c2670tll_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tll.values = true := by
  decide +kernel
theorem c2670tlr_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tlr.values = true := by
  decide +kernel
theorem c2670tl_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2670tll c2670tlr (by decide +kernel) c2670tll_closed c2670tlr_closed
theorem c2670trl_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670trl.values = true := by
  decide +kernel
theorem c2670trr_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670trr.values = true := by
  decide +kernel
theorem c2670tr_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2670trl c2670trr (by decide +kernel) c2670trl_closed c2670trr_closed
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2670tl c2670tr (by decide +kernel) c2670tl_closed c2670tr_closed
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 23070876677
noncomputable def c2671tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf39ce714003b62a9bd000f154e714003aa739c52a4e0000a040000003281000000006012728000180000a0001230a938003695
noncomputable def c2671tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4e7389f015201b627c000455389f0000a9ce27c0028db15260001153ce080002a71382000139c4e08000362a797
noncomputable def c2671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796930) c2671tl c2671tr
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9ce6a9ce2a98db100dad8a80018000), (unpackWindows 4 3 5 0x152549c0028000), c2671t⟩
theorem c2671tl_closed : every (GhostNGram.checkLocal c2671M c2671S 2) c2671tl.values = true := by
  decide +kernel
theorem c2671tr_closed : every (GhostNGram.checkLocal c2671M c2671S 2) c2671tr.values = true := by
  decide +kernel
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 2) c2671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796930) c2671tl c2671tr (by decide +kernel) c2671tl_closed c2671tr_closed
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 23077276677
noncomputable def c2672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133f4ffcfff3c31f0f0cfc00c3c3030f3cfc
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0fbcfe3ff7c320fc83fe
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2672t⟩
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tl.values = true := by
  decide +kernel
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 23080476677
noncomputable def c2673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7c3100c3c3030f00f1
noncomputable def c2673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcffef0c83f20ffbffe
noncomputable def c2673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2673tl c2673tr
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2673t⟩
theorem c2673tl_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tl.values = true := by
  decide +kernel
theorem c2673tr_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tr.values = true := by
  decide +kernel
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2673tl c2673tr (by decide +kernel) c2673tl_closed c2673tr_closed
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 23083676677
noncomputable def c2674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd3ff7c3100c3c3030f00f1
noncomputable def c2674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fef0f8cfef3f8ffe
noncomputable def c2674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2674tl c2674tr
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2674t⟩
theorem c2674tl_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674tl.values = true := by
  decide +kernel
theorem c2674tr_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674tr.values = true := by
  decide +kernel
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2674tl c2674tr (by decide +kernel) c2674tl_closed c2674tr_closed
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 23086876677
noncomputable def c2675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd3ff7c3100c3c3030f00f1
noncomputable def c2675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0ff8ffefffbcff
noncomputable def c2675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2675tl c2675tr
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2675t⟩
theorem c2675tl_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tl.values = true := by
  decide +kernel
theorem c2675tr_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tr.values = true := by
  decide +kernel
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2675tl c2675tr (by decide +kernel) c2675tl_closed c2675tr_closed
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 23093276677
noncomputable def c2676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f133f7c313ff3ffc03c4cfcf3f03f000c3c3030f03fc
noncomputable def c2676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3ffbffe0ffccfef3f83f23ff7c32f0f83fe
noncomputable def c2676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2676tl c2676tr
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2676t⟩
theorem c2676tl_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tl.values = true := by
  decide +kernel
theorem c2676tr_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tr.values = true := by
  decide +kernel
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2676tl c2676tr (by decide +kernel) c2676tl_closed c2676tr_closed
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 23099676677
noncomputable def c2677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcffe0fc83fefff8ffd33f7cfdf0c4030f0c0c3c03c7c32
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2677t⟩
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  decide +kernel
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 23102876677
noncomputable def c2678tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf39ce714003b62b9bd000f15ce714003ae739c52a4e0000a040000003281000000006012728000180000a0001230a938003695
noncomputable def c2678tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4e7389f015201b627c000457389f0000b9ce27c0028db15a6000115bce080002e71382000139c4e08000362b797
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796930) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9ce6b9ce2b98db100dad8ac0018000), (unpackWindows 4 3 5 0x152549c0028000), c2678t⟩
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tl.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tr.values = true := by
  decide +kernel
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796930) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 24706076677
noncomputable def c2679tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fdfcff400f1033c4f0fd0c0f03f3c000c3f03003cc3f031
noncomputable def c2679tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff03f0c33ff3c0c8f3f23ffc8f3ff
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2679t⟩
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tl.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tr.values = true := by
  decide +kernel
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 25474076677
noncomputable def c2680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0fcfc320fc83fff3f40f133f4c3c00c3c30f0c4ffd
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2680t⟩
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680t.values = true := by
  decide +kernel
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 181468677
noncomputable def c2681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cfcc0c40f1c3c0c3c00c0c3003c0cfc
noncomputable def c2681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f0c803ef0f80cdcfc4ff1ffc70cd
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2681t⟩
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tl.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tr.values = true := by
  decide +kernel
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 2690292677
noncomputable def c2682tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cf3303c00cf3f330000c330303ccc0303c
noncomputable def c2682tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0337c0f1f33c7c031cccf0f33cfccf000f1
noncomputable def c2682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c2682tll c2682tlr
noncomputable def c2682trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cb30f23c3c8f032cf334fccdff33430f2
noncomputable def c2682trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3ff00f3cc3ff003cf3c8fcf2ff3c8f00f
noncomputable def c2682tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2682trl c2682trr
noncomputable def c2682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2682tl c2682tr
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2682t⟩
theorem c2682tll_closed : every (GhostNGram.checkLocal c2682M c2682S 2) c2682tll.values = true := by
  decide +kernel
theorem c2682tlr_closed : every (GhostNGram.checkLocal c2682M c2682S 2) c2682tlr.values = true := by
  decide +kernel
theorem c2682tl_closed : every (GhostNGram.checkLocal c2682M c2682S 2) c2682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c2682tll c2682tlr (by decide +kernel) c2682tll_closed c2682tlr_closed
theorem c2682trl_closed : every (GhostNGram.checkLocal c2682M c2682S 2) c2682trl.values = true := by
  decide +kernel
theorem c2682trr_closed : every (GhostNGram.checkLocal c2682M c2682S 2) c2682trr.values = true := by
  decide +kernel
theorem c2682tr_closed : every (GhostNGram.checkLocal c2682M c2682S 2) c2682tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2682trl c2682trr (by decide +kernel) c2682trl_closed c2682trr_closed
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 2) c2682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2682tl c2682tr (by decide +kernel) c2682tl_closed c2682tr_closed
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 3970292677
noncomputable def c2683tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cf0333c0c0f0033c30cf333303ccc00330000c330300ccc3f330
noncomputable def c2683tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33343ccdf03340ccd3333400f1033c4c0313ccf3f33cf00c4c0cd
noncomputable def c2683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c2683tll c2683tlr
noncomputable def c2683trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c8ccf20c3cb30f23c3c8f032303c8c0323f337fccdf00cbc0f2
noncomputable def c2683trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30f3c03ff00fccc3f3003fc00cfcf20f3cb3cf2ff3cb300f
noncomputable def c2683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249074) c2683trl c2683trr
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2683t⟩
theorem c2683tll_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683tll.values = true := by
  decide +kernel
theorem c2683tlr_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683tlr.values = true := by
  decide +kernel
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c2683tll c2683tlr (by decide +kernel) c2683tll_closed c2683tlr_closed
theorem c2683trl_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683trl.values = true := by
  decide +kernel
theorem c2683trr_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683trr.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249074) c2683trl c2683trr (by decide +kernel) c2683trl_closed c2683trr_closed
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 5250292677
noncomputable def c2684tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca06aeb000060d59d00000a06357000cdd88d7a00317b17540000281000b2de22b0ab38072da0eaea01cb682a82800018000000000600e828000180000a000163235ecb788ac
noncomputable def c2684tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2c6a01c9dbfb1a807276feaea000100ebd88e5bae22ace000100e3570003b4baf560002acabd58e5bc5501560000e08b1a819beb95d50000e4540558e5bc1dec6a066fae40588e5bae2
noncomputable def c2684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1542967015701) c2684tl c2684tr
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe5b00e400300018000), (unpackWindows 14 3 5 0x235ef6352c6bd5d6bd880b18d5d5eac055aea859d0559c0028000), c2684t⟩
theorem c2684tl_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684tl.values = true := by
  decide +kernel
theorem c2684tr_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684tr.values = true := by
  decide +kernel
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1542967015701) c2684tl c2684tr (by decide +kernel) c2684tl_closed c2684tr_closed
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 7810292677
noncomputable def c2685tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb188e4ecd48c62393b350b18818ecd48c62063b3500588e4ecd4000a0001630ab38072ea000000000600e828000180fd8a0000600002cbba8ac
noncomputable def c2685tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca06318cbba8e459d00000a073fb00002818c62ceea390058cbba8e48e7e01cbb60058b3ba8e42c62ceea390b18cbba8e4
noncomputable def c2685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2447997193944) c2685tll c2685tlr
noncomputable def c2685trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb1c8072fba8c7201cbeea31c8e5dd7d01560000e0a31c800cfba2c7206775f631c819dd7d59d0000e4573fb000391501563977474b1c8e5dd7d
noncomputable def c2685trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8c6a01c9dde39f8003b4b8c6a0031ddcb1a80727778c623976ba8ab380004038c620676ba80588e5daea2c623976baa39f8000b33
noncomputable def c2685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762492607210) c2685trl c2685trr
noncomputable def c2685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3572070614541) c2685tl c2685tr
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x72e819d00e400300018000), (unpackWindows 12 3 5 0x8e7f18e4b1ce7f68c6258c405880ab59d0559c0028000), c2685t⟩
theorem c2685tll_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tll.values = true := by
  decide +kernel
theorem c2685tlr_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tlr.values = true := by
  decide +kernel
theorem c2685tl_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2447997193944) c2685tll c2685tlr (by decide +kernel) c2685tll_closed c2685tlr_closed
theorem c2685trl_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685trl.values = true := by
  decide +kernel
theorem c2685trr_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685trr.values = true := by
  decide +kernel
theorem c2685tr_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762492607210) c2685trl c2685trr (by decide +kernel) c2685trl_closed c2685trr_closed
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3572070614541) c2685tl c2685tr (by decide +kernel) c2685tl_closed c2685tr_closed
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 9090292677
noncomputable def c2686tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x35358e19b1d59d0000e0540558e19b1d59d00000a04002c1967bcaea70659ef00000003281000b0cd9eb0ab38070ca09ace01c3280002800058c00000000600e828000180aea60001632ba9c3367ac
noncomputable def c2686tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2bea01c199e6fa80706672bea01c34ccab380004039ace000100e6fa8070d33015e3866b680578e0cadad4de3832b680558000382015e3832d575378e0cb55d4d60000e0b5378e19ada
noncomputable def c2686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2155268291009) c2686tl c2686tr
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe1900e038300018000), (unpackWindows 13 3 5 0x3eba9bea57d6ba9ea6f015fa9ac055ace89ace559c0028000), c2686t⟩
theorem c2686tl_closed : every (GhostNGram.checkLocal c2686M c2686S 2) c2686tl.values = true := by
  decide +kernel
theorem c2686tr_closed : every (GhostNGram.checkLocal c2686M c2686S 2) c2686tr.values = true := by
  decide +kernel
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 2) c2686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2155268291009) c2686tl c2686tr (by decide +kernel) c2686tl_closed c2686tr_closed
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 11650292677
noncomputable def c2687tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x2c72000034854014b0d27581d0000000031404000569f48b742c7200000140400007d27450100885231a7d00000069f49d200001527583cb0000500000b0c0000000000c0072050000030014b1c00d27480022168c69f40
noncomputable def c2687tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x14b5d231a31fc52d768c68c7f0052cc68c697c000548c6903f0053c348c697c53d700348c7700000c690505c52c70000080300001a414200c014b31a7d74a00020c69f4a14014b000007020053c349d5d88000568c6902f
noncomputable def c2687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 35192578385) c2687tl c2687tr
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0xc69f0d275a31a48c69a7d200348c69031a30348c0000c0000), (unpackWindows 7 3 6 0x14f0052cb1c80002052c7000140000), c2687t⟩
theorem c2687tl_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687tl.values = true := by
  decide +kernel
theorem c2687tr_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687tr.values = true := by
  decide +kernel
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 35192578385) c2687tl c2687tr (by decide +kernel) c2687tl_closed c2687tr_closed
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 14210292677
noncomputable def c2688tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3fcf00c0f3f03c3ccc3f330000c33030fc0c3f0f0
noncomputable def c2688tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33400f1f0334f0cd3fcf3ff3c3ccf3f33c0fcf3c031
noncomputable def c2688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c2688tll c2688tlr
noncomputable def c2688trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c830f23c3cbf0f2fcf34f0323f337fccd3cf37f032
noncomputable def c2688trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fcf33ffccfff0fffc00cf03fff3c8f3f2fcfcbf03f
noncomputable def c2688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2688trl c2688trr
noncomputable def c2688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2688tl c2688tr
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c2688t⟩
theorem c2688tll_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688tll.values = true := by
  decide +kernel
theorem c2688tlr_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688tlr.values = true := by
  decide +kernel
theorem c2688tl_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c2688tll c2688tlr (by decide +kernel) c2688tll_closed c2688tlr_closed
theorem c2688trl_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688trl.values = true := by
  decide +kernel
theorem c2688trr_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688trr.values = true := by
  decide +kernel
theorem c2688tr_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2688trl c2688trr (by decide +kernel) c2688trl_closed c2688trr_closed
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2688tl c2688tr (by decide +kernel) c2688tl_closed c2688tr_closed
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 15490292677
noncomputable def c2689tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0303cfc0f0f330000c33030fc0c3f330
noncomputable def c2689tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0337f0f1ff3c7f0313ccf3f33cf00c400f1
noncomputable def c2689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c2689tll c2689tlr
noncomputable def c2689trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3cbf0320c3cbfccdfc3343ccd3f334f032
noncomputable def c2689trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfff03f3ccfff0030f3c8fcf2ff3c8f03f
noncomputable def c2689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2689trl c2689trr
noncomputable def c2689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2689tl c2689tr
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c2689t⟩
theorem c2689tll_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689tll.values = true := by
  decide +kernel
theorem c2689tlr_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689tlr.values = true := by
  decide +kernel
theorem c2689tl_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c2689tll c2689tlr (by decide +kernel) c2689tll_closed c2689tlr_closed
theorem c2689trl_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689trl.values = true := by
  decide +kernel
theorem c2689trr_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689trr.values = true := by
  decide +kernel
theorem c2689tr_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2689trl c2689trr (by decide +kernel) c2689trl_closed c2689trr_closed
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2689tl c2689tr (by decide +kernel) c2689tl_closed c2689tr_closed
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 16770292677
noncomputable def c2690tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf334fccd003c7f33cf00c7c0cd0ccf0303c00cf0f330000c33030fccc0f33c
noncomputable def c2690tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33ffccfcf03fff3cbf003fc0fff0f20f3c830f23c0cbf0323c3c8fcf2
noncomputable def c2690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c2690tl c2690tr
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c2690t⟩
theorem c2690tl_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690tl.values = true := by
  decide +kernel
theorem c2690tr_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690tr.values = true := by
  decide +kernel
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c2690tl c2690tr (by decide +kernel) c2690tl_closed c2690tr_closed
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
