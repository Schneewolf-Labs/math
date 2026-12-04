import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c2840M : Machine 4 := unpackMachine4 19107843477
noncomputable def c2840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0b3c23308f02fc0bcc20c0b0c1f00bc3c00c0c3c0307302
noncomputable def c2840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc0fc0f3c3ccc3f30cfcfec0cf0feff080fe33fbc33
noncomputable def c2840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2840tl c2840tr
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2840t⟩
theorem c2840tl_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840tl.values = true := by
  decide +kernel
theorem c2840tr_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840tr.values = true := by
  decide +kernel
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2840tl c2840tr (by decide +kernel) c2840tl_closed c2840tr_closed
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 19107843537
noncomputable def c2841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc083c2fff00c10f07cfc0ff3c3c00c03f033f0ffc
noncomputable def c2841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc0f3f3fbc330fcc0ff
noncomputable def c2841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2841tl c2841tr
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2841t⟩
theorem c2841tl_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tl.values = true := by
  decide +kernel
theorem c2841tr_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tr.values = true := by
  decide +kernel
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2841tl c2841tr (by decide +kernel) c2841tl_closed c2841tr_closed
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 19111051217
noncomputable def c2842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0bc0d0c08cc100c30300307cc1
noncomputable def c2842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f330ffcfe3cfbf3e33fbc33
noncomputable def c2842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2842tl c2842tr
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2842t⟩
theorem c2842tl_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tl.values = true := by
  decide +kernel
theorem c2842tr_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tr.values = true := by
  decide +kernel
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2842tl c2842tr (by decide +kernel) c2842tl_closed c2842tr_closed
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 19123843237
noncomputable def c2843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff33fbc3303cc0c10c080cc00c000c0f303c2
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2843t⟩
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  decide +kernel
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 19123843297
noncomputable def c2844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3303ccc3f0c083c200c03cc0304cfe
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2844t⟩
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  decide +kernel
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 19123843337
noncomputable def c2845tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030c3c30c0c00c03300033c0c
noncomputable def c2845tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff8cfef3f83023f33fcc03043c2
noncomputable def c2845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2845tll c2845tlr
noncomputable def c2845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fffccc3ff3cfc33fccc0f30fccf3f
noncomputable def c2845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2845tl c2845tr
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2845t⟩
theorem c2845tll_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tll.values = true := by
  decide +kernel
theorem c2845tlr_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tlr.values = true := by
  decide +kernel
theorem c2845tl_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2845tll c2845tlr (by decide +kernel) c2845tll_closed c2845tlr_closed
theorem c2845tr_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tr.values = true := by
  decide +kernel
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2845tl c2845tr (by decide +kernel) c2845tl_closed c2845tr_closed
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 19123843377
noncomputable def c2846tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c00f00333ccc
noncomputable def c2846tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fbf3e33f833e0f043020f08f3e
noncomputable def c2846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2846tll c2846tlr
noncomputable def c2846trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f3ffcc0f3fffbc33fccfcf3
noncomputable def c2846trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c2846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c2846trl c2846trr
noncomputable def c2846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2846tl c2846tr
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2846t⟩
theorem c2846tll_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tll.values = true := by
  decide +kernel
theorem c2846tlr_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tlr.values = true := by
  decide +kernel
theorem c2846tl_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2846tll c2846tlr (by decide +kernel) c2846tll_closed c2846tlr_closed
theorem c2846trl_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846trl.values = true := by
  decide +kernel
theorem c2846trr_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846trr.values = true := by
  decide +kernel
theorem c2846tr_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c2846trl c2846trr (by decide +kernel) c2846trl_closed c2846trr_closed
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2846tl c2846tr (by decide +kernel) c2846tl_closed c2846tr_closed
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 19123843397
noncomputable def c2847tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203043c10c08fcc00c03f00f33fcc
noncomputable def c2847tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fff8c33f0cc3fe03f8cfef3f8ffe
noncomputable def c2847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2847tll c2847tlr
noncomputable def c2847trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3fcfff300ffcf3fccc0f333cc3f3
noncomputable def c2847trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c2847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c2847trl c2847trr
noncomputable def c2847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2847tl c2847tr
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2847t⟩
theorem c2847tll_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tll.values = true := by
  decide +kernel
theorem c2847tlr_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tlr.values = true := by
  decide +kernel
theorem c2847tl_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2847tll c2847tlr (by decide +kernel) c2847tll_closed c2847tlr_closed
theorem c2847trl_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847trl.values = true := by
  decide +kernel
theorem c2847trr_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847trr.values = true := by
  decide +kernel
theorem c2847tr_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c2847trl c2847trr (by decide +kernel) c2847trl_closed c2847trr_closed
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2847tl c2847tr (by decide +kernel) c2847tl_closed c2847tr_closed
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 19123843477
noncomputable def c2848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3303ccc3f0c083c200c03fc0304cfe
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2848t⟩
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848t.values = true := by
  decide +kernel
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 19123843497
noncomputable def c2849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff0cc0f3f0fccfe0c083c2fff00300ff0ffc0307cfe
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2849t⟩
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849t.values = true := by
  decide +kernel
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 19123843537
noncomputable def c2850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f83c10c083c23ff3ffc00c03f00ff00c1
noncomputable def c2850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff03cc3f330fccff
noncomputable def c2850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2850tl c2850tr
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2850t⟩
theorem c2850tl_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850tl.values = true := by
  decide +kernel
theorem c2850tr_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850tr.values = true := by
  decide +kernel
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2850tl c2850tr (by decide +kernel) c2850tl_closed c2850tr_closed
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 19123843577
noncomputable def c2851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83fe0c083c233fbffc03043fc00c03f03ff03c1
noncomputable def c2851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc0f3fffbc330fcc0ff
noncomputable def c2851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2851tl c2851tr
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2851t⟩
theorem c2851tl_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tl.values = true := by
  decide +kernel
theorem c2851tr_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tr.values = true := by
  decide +kernel
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2851tl c2851tr (by decide +kernel) c2851tl_closed c2851tr_closed
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 19123843597
noncomputable def c2852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3c233fbcfefff00c100c03fc3ff0302
noncomputable def c2852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c2852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2852tl c2852tr
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2852t⟩
theorem c2852tl_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852tl.values = true := by
  decide +kernel
theorem c2852tr_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852tr.values = true := by
  decide +kernel
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2852tl c2852tr (by decide +kernel) c2852tl_closed c2852tr_closed
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 19127091217
noncomputable def c2853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fe03f34030200f080cc1000c00f300030403cd
noncomputable def c2853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff0c0fc3f3f003fcf3f33c0cc00f3033ccfff3
noncomputable def c2853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c2853tl c2853tr
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2853t⟩
theorem c2853tl_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tl.values = true := by
  decide +kernel
theorem c2853tr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tr.values = true := by
  decide +kernel
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c2853tl c2853tr (by decide +kernel) c2853tl_closed c2853tr_closed
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
