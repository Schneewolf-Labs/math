import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2779M : Machine 4 := unpackMachine4 21742883337
noncomputable def c2779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x332ff300c10f30cccf330fcc3c33c0c0c3000c00c03303033f0c
noncomputable def c2779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffff3f0fccfffccfffef0cff3e3fcbc3ef3fbcf3
noncomputable def c2779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2779tl c2779tr
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2779t⟩
theorem c2779tl_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tl.values = true := by
  decide +kernel
theorem c2779tr_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tr.values = true := by
  decide +kernel
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2779tl c2779tr (by decide +kernel) c2779tl_closed c2779tr_closed
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 21742883377
noncomputable def c2780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f833e33c83c10cc8ff2ff303cc3f30ccc00c03f0f3300c1
noncomputable def c2780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff3fcccf3f3cfffefcfbcfef0cfff3
noncomputable def c2780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2780tl c2780tr
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2780t⟩
theorem c2780tl_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tl.values = true := by
  decide +kernel
theorem c2780tr_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tr.values = true := by
  decide +kernel
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2780tl c2780tr (by decide +kernel) c2780tl_closed c2780tr_closed
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 21742883397
noncomputable def c2781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fbc3efcf8cf20f043323fcbfcc0f30fcc333003003c00ccf3300c1
noncomputable def c2781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccffffcfcf30fcff33f0cc33303cfc3f
noncomputable def c2781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2781tl c2781tr
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2781t⟩
theorem c2781tl_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tl.values = true := by
  decide +kernel
theorem c2781tr_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tr.values = true := by
  decide +kernel
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2781tl c2781tr (by decide +kernel) c2781tl_closed c2781tr_closed
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 21742883477
noncomputable def c2782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcfef0f8cfef0cc332fff00c10ff003033f3cfc3ff0cf2
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2782t⟩
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  decide +kernel
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 21742883497
noncomputable def c2783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf2f0fbc33fff00c100c03fc3ff0332
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2783t⟩
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  decide +kernel
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 21742883537
noncomputable def c2784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbffc03043c1f3f03fc00c03f033f0ffc
noncomputable def c2784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fccfff3ffffe3fcbc3ef3fbc33
noncomputable def c2784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2784tl c2784tr
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2784t⟩
theorem c2784tl_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tl.values = true := by
  decide +kernel
theorem c2784tr_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tr.values = true := by
  decide +kernel
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2784tl c2784tr (by decide +kernel) c2784tl_closed c2784tr_closed
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 21742883577
noncomputable def c2785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc80c10cc8cf20ff0ffc00c0cfcf3f3ffc
noncomputable def c2785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffe33fbcfe0ffbc33
noncomputable def c2785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2785tl c2785tr
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2785t⟩
theorem c2785tl_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tl.values = true := by
  decide +kernel
theorem c2785tr_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tr.values = true := by
  decide +kernel
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2785tl c2785tr (by decide +kernel) c2785tl_closed c2785tr_closed
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 21742883597
noncomputable def c2786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33233cbffc03043c1f3f03fc00c03f033f0ffc
noncomputable def c2786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f3f0fbcfefffbc3f
noncomputable def c2786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2786tl c2786tr
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2786t⟩
theorem c2786tl_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tl.values = true := by
  decide +kernel
theorem c2786tr_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tr.values = true := by
  decide +kernel
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2786tl c2786tr (by decide +kernel) c2786tl_closed c2786tr_closed
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 53283237
noncomputable def c2787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2f0fbf32ccc8f3233c80c1c304ccc00c300cf330332
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2787t⟩
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  decide +kernel
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 117315257
noncomputable def c2788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f800333c8f32fccbcf20ccb0c1c037ccc00c0ccc0307332
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2788t⟩
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788t.values = true := by
  decide +kernel
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 181315257
noncomputable def c2789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c30700d00c800100c0cccf3300c1
noncomputable def c2789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cbcf2f0f8f32f0c8332cccbf32
noncomputable def c2789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2789tl c2789tr
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2789t⟩
theorem c2789tl_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tl.values = true := by
  decide +kernel
theorem c2789tr_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tr.values = true := by
  decide +kernel
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2789tl c2789tr (by decide +kernel) c2789tl_closed c2789tr_closed
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 245315257
noncomputable def c2790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cb00d00c80c100c0cccf3330c1
noncomputable def c2790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf2f0fbf320ccb3323cc8cf2
noncomputable def c2790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2790tl c2790tr
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2790t⟩
theorem c2790tl_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790tl.values = true := by
  decide +kernel
theorem c2790tr_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790tr.values = true := by
  decide +kernel
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2790tl c2790tr (by decide +kernel) c2790tl_closed c2790tr_closed
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 309315257
noncomputable def c2791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f800333c8f32fccbcf20ccb0c1c037ccc00c0ccc0307332
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2791t⟩
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  decide +kernel
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 501315257
noncomputable def c2792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0c1c034032000700100c0cccf3300c1
noncomputable def c2792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cbcf2f0f8f32f0c8332cccbf32
noncomputable def c2792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2792tl c2792tr
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2792t⟩
theorem c2792tl_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tl.values = true := by
  decide +kernel
theorem c2792tr_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tr.values = true := by
  decide +kernel
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2792tl c2792tr (by decide +kernel) c2792tl_closed c2792tr_closed
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 565315257
noncomputable def c2793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c034032c0c80c100c0cccf3330c1
noncomputable def c2793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf2f0fbf320ccb3323cc8cf2
noncomputable def c2793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2793tl c2793tr
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2793t⟩
theorem c2793tl_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tl.values = true := by
  decide +kernel
theorem c2793tr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tr.values = true := by
  decide +kernel
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2793tl c2793tr (by decide +kernel) c2793tl_closed c2793tr_closed
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 885315257
noncomputable def c2794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf2f0fbf32ccc8f3233cbc32c034c3203040303333cccc304332
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2794t⟩
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  decide +kernel
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 949315257
noncomputable def c2795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03330cfcf2fcc8cf2f0fb332c03433203040303333cccc304f32
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2795t⟩
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  decide +kernel
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 1141315257
noncomputable def c2796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f803333c8f32fccbcf20ccb0c1c037ccc00c0ccc0307332
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2796t⟩
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  decide +kernel
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 1205315257
noncomputable def c2797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0c1003700d3333ccc00c00ccc3300c1
noncomputable def c2797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c8c3ef0fb0f23ccbf3203c8cf2
noncomputable def c2797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2797tl c2797tr
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2797t⟩
theorem c2797tl_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tl.values = true := by
  decide +kernel
theorem c2797tr_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tr.values = true := by
  decide +kernel
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2797tl c2797tr (by decide +kernel) c2797tl_closed c2797tr_closed
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 117355257
noncomputable def c2798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc1c034cc13f300c10f070f0cfc333000c303003c0ccc
noncomputable def c2798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cf03fcfbcfefff8ff2f0f8332c3373cd33c833e
noncomputable def c2798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2798tl c2798tr
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2798t⟩
theorem c2798tl_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tl.values = true := by
  decide +kernel
theorem c2798tr_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tr.values = true := by
  decide +kernel
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2798tl c2798tr (by decide +kernel) c2798tl_closed c2798tr_closed
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 309355257
noncomputable def c2799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb00d0cc80c100c0cccf3330c1
noncomputable def c2799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300fc3efcc8cf2f3c8003
noncomputable def c2799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2799tl c2799tr
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2799t⟩
theorem c2799tl_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tl.values = true := by
  decide +kernel
theorem c2799tr_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tr.values = true := by
  decide +kernel
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2799tl c2799tr (by decide +kernel) c2799tl_closed c2799tr_closed
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 437355257
noncomputable def c2800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f330001c007c0c00c000c3030ccc
noncomputable def c2800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3e300c33200c8c32f0c8cf2
noncomputable def c2800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2800tl c2800tr
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2800t⟩
theorem c2800tl_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tl.values = true := by
  decide +kernel
theorem c2800tr_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tr.values = true := by
  decide +kernel
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2800tl c2800tr (by decide +kernel) c2800tl_closed c2800tr_closed
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 501355257
noncomputable def c2801t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30033c0f8000300cc8f032fc0c830f2000c8000d300340001000c030cc003043032
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2801t⟩
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801t.values = true := by
  decide +kernel
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 565355257
noncomputable def c2802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3700dcc370cd3f300c100c00f033303c1
noncomputable def c2802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03f3fbffe300fc3e33c8ff200fbf3e
noncomputable def c2802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2802tl c2802tr
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2802t⟩
theorem c2802tl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tl.values = true := by
  decide +kernel
theorem c2802tr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tr.values = true := by
  decide +kernel
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2802tl c2802tr (by decide +kernel) c2802tl_closed c2802tr_closed
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 821355257
noncomputable def c2803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3400dc0343c10307cc1ff04f013007c01333003003c00cc3f33f01
noncomputable def c2803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3300ccc33f3f8f3efcfbffe30f8ff200f8332c3373cd33cbc3e
noncomputable def c2803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2803tl c2803tr
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2803t⟩
theorem c2803tl_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tl.values = true := by
  decide +kernel
theorem c2803tr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tr.values = true := by
  decide +kernel
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2803tl c2803tr (by decide +kernel) c2803tl_closed c2803tr_closed
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 949355257
noncomputable def c2804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccf2f0f8c33030700d00c0cccf330332
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2804t⟩
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  decide +kernel
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 1077355257
noncomputable def c2805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30dcc343c1003700d3330fcc00c00f003300c1
noncomputable def c2805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc333ccfcfefff80333fcbc3ecf3433233cbf3e
noncomputable def c2805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2805tl c2805tr
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2805t⟩
theorem c2805tl_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tl.values = true := by
  decide +kernel
theorem c2805tr_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tr.values = true := by
  decide +kernel
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2805tl c2805tr (by decide +kernel) c2805tl_closed c2805tr_closed
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 1141355257
noncomputable def c2806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc33333cbc3efcfb30d03340c100c0cccc034332
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2806t⟩
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  decide +kernel
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 1205355257
noncomputable def c2807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3700dcc370cd3f300c100c03f033303c1
noncomputable def c2807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33f3fbffe30cff3e33c8ff2f0f80fe
noncomputable def c2807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2807tl c2807tr
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2807t⟩
theorem c2807tl_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tl.values = true := by
  decide +kernel
theorem c2807tr_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tr.values = true := by
  decide +kernel
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2807tl c2807tr (by decide +kernel) c2807tl_closed c2807tr_closed
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 181395257
noncomputable def c2808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cb0c1c0f700100c0cccf3300c1
noncomputable def c2808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300fcf2f0fbf320ccb3323cc8cf2
noncomputable def c2808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2808tl c2808tr
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2808t⟩
theorem c2808tl_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tl.values = true := by
  decide +kernel
theorem c2808tr_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tr.values = true := by
  decide +kernel
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2808tl c2808tr (by decide +kernel) c2808tl_closed c2808tr_closed
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 245395257
noncomputable def c2809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cb03dc0c80c100c0cccf3330c1
noncomputable def c2809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300fcf2f0fbf320ccb3323cc8cf2
noncomputable def c2809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2809tl c2809tr
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2809t⟩
theorem c2809tl_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tl.values = true := by
  decide +kernel
theorem c2809tr_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tr.values = true := by
  decide +kernel
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2809tl c2809tr (by decide +kernel) c2809tl_closed c2809tr_closed
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 309395257
noncomputable def c2810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c003c00fcf2fcc8cf2f0fb332c0f433203040303333cccc304f32
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2810t⟩
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  decide +kernel
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 437395257
noncomputable def c2811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80c1c30703d3333ccc00c000cc030001
noncomputable def c2811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300ccf2f3cbc3eccc8f3230cbc320ccbf32
noncomputable def c2811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2811tl c2811tr
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2811t⟩
theorem c2811tl_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tl.values = true := by
  decide +kernel
theorem c2811tr_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tr.values = true := by
  decide +kernel
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2811tl c2811tr (by decide +kernel) c2811tl_closed c2811tr_closed
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 501395257
noncomputable def c2812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03f3cbc3efccb3323cc8cf2c0f70c100f7ccc00c0ccc0304332
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2812t⟩
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  decide +kernel
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 821395257
noncomputable def c2813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0040c1c304ccc00c00ccc333ccc
noncomputable def c2813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33f3c8c3ef0fbf320ccb3323cc8cf2
noncomputable def c2813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2813tl c2813tr
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2813t⟩
theorem c2813tl_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tl.values = true := by
  decide +kernel
theorem c2813tr_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tr.values = true := by
  decide +kernel
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2813tl c2813tr (by decide +kernel) c2813tl_closed c2813tr_closed
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 885395257
noncomputable def c2814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33f3cbc3efccb3323cc8cf2f0cb0c1c0f7ccc00c0ccc0304332
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2814t⟩
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814t.values = true := by
  decide +kernel
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 949395257
noncomputable def c2815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0f8c3333c8f32fccbcf20ccb0c1c0f7ccc00c0ccc0307332
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2815t⟩
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  decide +kernel
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 1077395257
noncomputable def c2816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40c1c304ccc00c00ccc333ccc
noncomputable def c2816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfcf2f0fbf320ccb3323cc8cf2
noncomputable def c2816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2816tl c2816tr
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2816t⟩
theorem c2816tl_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tl.values = true := by
  decide +kernel
theorem c2816tr_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tr.values = true := by
  decide +kernel
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2816tl c2816tr (by decide +kernel) c2816tl_closed c2816tr_closed
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 245435257
noncomputable def c2817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd0ccb0fd0f0703d0ff4ccc3f303f000c0cf03fc00c1
noncomputable def c2817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3cffbffe330f0fef3fbc3e3fcb03e03f83fe
noncomputable def c2817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2817tl c2817tr
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2817t⟩
theorem c2817tl_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tl.values = true := by
  decide +kernel
theorem c2817tr_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tr.values = true := by
  decide +kernel
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2817tl c2817tr (by decide +kernel) c2817tl_closed c2817tr_closed
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 437435257
noncomputable def c2818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cc8cf2f0f80c100c030c333303d
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2818t⟩
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  decide +kernel
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 565435257
noncomputable def c2819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff703dccf70fd3f300c100c00f033303c1
noncomputable def c2819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3f3fbffe330c33e33c8ff2f0fbf3e
noncomputable def c2819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2819tl c2819tr
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2819t⟩
theorem c2819tl_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819tl.values = true := by
  decide +kernel
theorem c2819tr_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819tr.values = true := by
  decide +kernel
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2819tl c2819tr (by decide +kernel) c2819tl_closed c2819tr_closed
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 1077435257
noncomputable def c2820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f43c1c0f40fd0f30fcc00c03f033300c1
noncomputable def c2820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfffe33cc3f33fcbc3ecff433233cbcfe
noncomputable def c2820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2820tl c2820tr
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2820t⟩
theorem c2820tl_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tl.values = true := by
  decide +kernel
theorem c2820tr_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tr.values = true := by
  decide +kernel
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2820tl c2820tr (by decide +kernel) c2820tl_closed c2820tr_closed
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 1141435257
noncomputable def c2821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fdc0f70fd0ff40c100c0ccc3f303c1
noncomputable def c2821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcfcfe33c8ff2f0fbffe
noncomputable def c2821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2821tl c2821tr
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2821t⟩
theorem c2821tl_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tl.values = true := by
  decide +kernel
theorem c2821tr_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tr.values = true := by
  decide +kernel
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2821tl c2821tr (by decide +kernel) c2821tl_closed c2821tr_closed
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 1205435257
noncomputable def c2822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd0f0703dc3f4fcc00c03f033300c1
noncomputable def c2822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cfcfe33c8ff2f0f83fe
noncomputable def c2822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2822tl c2822tr
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2822t⟩
theorem c2822tl_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tl.values = true := by
  decide +kernel
theorem c2822tr_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tr.values = true := by
  decide +kernel
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2822tl c2822tr (by decide +kernel) c2822tl_closed c2822tr_closed
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 117355277
noncomputable def c2823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34fcc03043c10fc0ff000c00f033c0ccc
noncomputable def c2823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fb3fefffbc3e33c8ff2c0fb0fe
noncomputable def c2823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2823tl c2823tr
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2823t⟩
theorem c2823tl_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tl.values = true := by
  decide +kernel
theorem c2823tr_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tr.values = true := by
  decide +kernel
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2823tl c2823tr (by decide +kernel) c2823tl_closed c2823tr_closed
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 181355277
noncomputable def c2824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203043c10f34ccc00c0cf03fc0fcc
noncomputable def c2824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f3fefffb0fe3fcb03ef0fbcfe
noncomputable def c2824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2824tl c2824tr
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2824t⟩
theorem c2824tl_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tl.values = true := by
  decide +kernel
theorem c2824tr_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tr.values = true := by
  decide +kernel
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2824tl c2824tr (by decide +kernel) c2824tl_closed c2824tr_closed
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 245355277
noncomputable def c2825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf20cc80f20f04fcc03043cd3330ff00330cf000c00f00fc03cc
noncomputable def c2825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8303cffbcfe0ff8ffec3fbc3e03fb03e3fc803e30f8cfe
noncomputable def c2825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2825tl c2825tr
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2825t⟩
theorem c2825tl_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825tl.values = true := by
  decide +kernel
theorem c2825tr_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825tr.values = true := by
  decide +kernel
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2825tl c2825tr (by decide +kernel) c2825tl_closed c2825tr_closed
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 437355277
noncomputable def c2826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203043cd0cc8ccc00c0cf03fc0fcc
noncomputable def c2826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fb3fefffbf3ec0fbc3eccfb0fe
noncomputable def c2826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2826tl c2826tr
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2826t⟩
theorem c2826tl_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tl.values = true := by
  decide +kernel
theorem c2826tr_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tr.values = true := by
  decide +kernel
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2826tl c2826tr (by decide +kernel) c2826tl_closed c2826tr_closed
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 629355277
noncomputable def c2827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc83cd0cc8cf23330fcc00c0cf03fc00c1
noncomputable def c2827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303cffbffe000f0fef0fb33efcfbcfe
noncomputable def c2827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2827tl c2827tr
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2827t⟩
theorem c2827tl_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827tl.values = true := by
  decide +kernel
theorem c2827tr_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827tr.values = true := by
  decide +kernel
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2827tl c2827tr (by decide +kernel) c2827tl_closed c2827tr_closed
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 757355277
noncomputable def c2828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10f34ccc00c0cf03fc0fcc
noncomputable def c2828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf3fefffb0fe3fcb03ef0fbcfe
noncomputable def c2828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2828tl c2828tr
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2828t⟩
theorem c2828tl_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tl.values = true := by
  decide +kernel
theorem c2828tr_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tr.values = true := by
  decide +kernel
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2828tl c2828tr (by decide +kernel) c2828tl_closed c2828tr_closed
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 821355277
noncomputable def c2829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3433233043c13f04ccc3f30cf000c00f03fc00c1
noncomputable def c2829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0ccf0fef3fb3fe0cfb33e3fcb03ef0fbf3e
noncomputable def c2829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2829tl c2829tr
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2829t⟩
theorem c2829tl_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tl.values = true := by
  decide +kernel
theorem c2829tr_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tr.values = true := by
  decide +kernel
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2829tl c2829tr (by decide +kernel) c2829tl_closed c2829tr_closed
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 885355277
noncomputable def c2830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10f34ccc00c0cf03fc0fcc
noncomputable def c2830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf3fefffb0fe3fcb03ef0fbcfe
noncomputable def c2830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2830tl c2830tr
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2830t⟩
theorem c2830tl_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tl.values = true := by
  decide +kernel
theorem c2830tr_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tr.values = true := by
  decide +kernel
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2830tl c2830tr (by decide +kernel) c2830tl_closed c2830tr_closed
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 1077355277
noncomputable def c2831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80c10f043cd3fc0ccc00c00f033c0fcc
noncomputable def c2831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfcfecffbffeccfbf3e3fcb03ef0fb0fe
noncomputable def c2831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2831tl c2831tr
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2831t⟩
theorem c2831tl_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tl.values = true := by
  decide +kernel
theorem c2831tr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tr.values = true := by
  decide +kernel
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2831tl c2831tr (by decide +kernel) c2831tl_closed c2831tr_closed
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 1141355277
noncomputable def c2832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203043cd0cc8ccc00c0cf03fc0fcc
noncomputable def c2832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f3fb3fefffbf3ec0fbc3eccfb0fe
noncomputable def c2832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2832tl c2832tr
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2832t⟩
theorem c2832tl_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tl.values = true := by
  decide +kernel
theorem c2832tr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tr.values = true := by
  decide +kernel
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2832tl c2832tr (by decide +kernel) c2832tl_closed c2832tr_closed
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 1205355277
noncomputable def c2833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf233c83cd03043c10cc80cc3330cf000c00f03fc0fcc
noncomputable def c2833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0ccfcfefcfb0fecff833eccf8c3e00fb03ef0f8f3e
noncomputable def c2833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2833tl c2833tr
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2833t⟩
theorem c2833tl_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tl.values = true := by
  decide +kernel
theorem c2833tr_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tr.values = true := by
  decide +kernel
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2833tl c2833tr (by decide +kernel) c2833tl_closed c2833tr_closed
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 1269355277
noncomputable def c2834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc83cd0cc8cf23330fcc00c0cf03fc00c1
noncomputable def c2834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfffe0ccc0f3c3fbcfef0fb33efcfb3fe
noncomputable def c2834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2834tl c2834tr
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2834t⟩
theorem c2834tl_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tl.values = true := by
  decide +kernel
theorem c2834tr_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tr.values = true := by
  decide +kernel
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2834tl c2834tr (by decide +kernel) c2834tl_closed c2834tr_closed
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 117435277
noncomputable def c2835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf043fd0f30fcc0304ff00330cf000c00f00fc0ccc
noncomputable def c2835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83c3f3f83fecffbc3e03f803e33c8ff2c0fb0fe
noncomputable def c2835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2835tl c2835tr
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2835t⟩
theorem c2835tl_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tl.values = true := by
  decide +kernel
theorem c2835tr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tr.values = true := by
  decide +kernel
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2835tl c2835tr (by decide +kernel) c2835tl_closed c2835tr_closed
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 181435277
noncomputable def c2836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203040fd0ff4ccc00c0cf03fc0fcc
noncomputable def c2836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3fefffb0fe3fcb03ef0fbcfe
noncomputable def c2836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2836tl c2836tr
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2836t⟩
theorem c2836tl_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tl.values = true := by
  decide +kernel
theorem c2836tr_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tr.values = true := by
  decide +kernel
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2836tl c2836tr (by decide +kernel) c2836tl_closed c2836tr_closed
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 245435277
noncomputable def c2837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80c10f043fd3fc0ccc00c0cf00fc0fcc
noncomputable def c2837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fecffbffe03fb0fe3fcb03ef0fbcfe
noncomputable def c2837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2837tl c2837tr
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2837t⟩
theorem c2837tl_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837tl.values = true := by
  decide +kernel
theorem c2837tr_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837tr.values = true := by
  decide +kernel
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2837tl c2837tr (by decide +kernel) c2837tl_closed c2837tr_closed
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 437435277
noncomputable def c2838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80c10ff43323fc0ccc00c033033c0fcc
noncomputable def c2838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fb3fefffbf3ec0fbc3eccfb0fe
noncomputable def c2838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2838tl c2838tr
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2838t⟩
theorem c2838tl_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838tl.values = true := by
  decide +kernel
theorem c2838tr_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838tr.values = true := by
  decide +kernel
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2838tl c2838tr (by decide +kernel) c2838tl_closed c2838tr_closed
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 565435277
noncomputable def c2839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10ff4ccc00c0cf03fc0fcc
noncomputable def c2839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3fefffb0fe3fcb03ef0fbcfe
noncomputable def c2839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2839tl c2839tr
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2839t⟩
theorem c2839tl_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tl.values = true := by
  decide +kernel
theorem c2839tr_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tr.values = true := by
  decide +kernel
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2839tl c2839tr (by decide +kernel) c2839tl_closed c2839tr_closed
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 629435277
noncomputable def c2840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc83fd0cc8cf23330fcc00c0cf03fc00c1
noncomputable def c2840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fffe000c303c3fbcfef0fb33efcfb3fe
noncomputable def c2840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2840tl c2840tr
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2840t⟩
theorem c2840tl_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840tl.values = true := by
  decide +kernel
theorem c2840tr_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840tr.values = true := by
  decide +kernel
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2840tl c2840tr (by decide +kernel) c2840tl_closed c2840tr_closed
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 757435277
noncomputable def c2841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10ff4ccc00c0cf03fc0fcc
noncomputable def c2841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3fefffb0fe3fcb03ef0fbcfe
noncomputable def c2841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2841tl c2841tr
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2841t⟩
theorem c2841tl_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tl.values = true := by
  decide +kernel
theorem c2841tr_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tr.values = true := by
  decide +kernel
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2841tl c2841tr (by decide +kernel) c2841tl_closed c2841tr_closed
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 885435277
noncomputable def c2842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8cf203043c10ff4ccc0f303f000c0cf03fc0fcc
noncomputable def c2842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcc3fecff8ffec3f8cfec0fbc3e03fbcfe
noncomputable def c2842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2842tl c2842tr
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2842t⟩
theorem c2842tl_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tl.values = true := by
  decide +kernel
theorem c2842tr_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tr.values = true := by
  decide +kernel
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2842tl c2842tr (by decide +kernel) c2842tl_closed c2842tr_closed
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 1077435277
noncomputable def c2843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3f300c10f04ff000c0cf00fc0ccc
noncomputable def c2843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f3fb3fefffbc3e33c8ff2c0fb0fe
noncomputable def c2843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2843tl c2843tr
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2843t⟩
theorem c2843tl_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tl.values = true := by
  decide +kernel
theorem c2843tr_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tr.values = true := by
  decide +kernel
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2843tl c2843tr (by decide +kernel) c2843tl_closed c2843tr_closed
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 1141435277
noncomputable def c2844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203043c10ff4ccc00c0cf03fc0fcc
noncomputable def c2844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3fefffb0fe3fcb03ef0fbcfe
noncomputable def c2844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2844tl c2844tr
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2844t⟩
theorem c2844tl_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tl.values = true := by
  decide +kernel
theorem c2844tr_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tr.values = true := by
  decide +kernel
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2844tl c2844tr (by decide +kernel) c2844tl_closed c2844tr_closed
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 1205435277
noncomputable def c2845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8cf203043c10ff4ccc0f303f000c0cf03fc0fcc
noncomputable def c2845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f30ffb3fe3ffb0fe33fbc3e3fcb03e03fbcfe
noncomputable def c2845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2845tl c2845tr
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2845t⟩
theorem c2845tl_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tl.values = true := by
  decide +kernel
theorem c2845tr_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tr.values = true := by
  decide +kernel
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2845tl c2845tr (by decide +kernel) c2845tl_closed c2845tr_closed
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 1269435277
noncomputable def c2846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10ff4ccc00c0cf03fc0fcc
noncomputable def c2846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3fefffb0fe3fcb03ef0fbcfe
noncomputable def c2846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2846tl c2846tr
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2846t⟩
theorem c2846tl_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tl.values = true := by
  decide +kernel
theorem c2846tr_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tr.values = true := by
  decide +kernel
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2846tl c2846tr (by decide +kernel) c2846tl_closed c2846tr_closed
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 1333283297
noncomputable def c2847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ec03ccf23ccbf32f3cb0c10ccbccc00c0ccc0307332
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2847t⟩
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847t.values = true := by
  decide +kernel
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 2613283297
noncomputable def c2848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c304032c0c800100c0cccf3300c1
noncomputable def c2848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fcf2f0fbf320ccb3323cc8cf2
noncomputable def c2848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2848tl c2848tr
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2848t⟩
theorem c2848tl_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tl.values = true := by
  decide +kernel
theorem c2848tr_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tr.values = true := by
  decide +kernel
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2848tl c2848tr (by decide +kernel) c2848tl_closed c2848tr_closed
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 3893283297
noncomputable def c2849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fcf2f0fbf32ccc8f3233cbc3200c8c3203040303333cccc304332
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2849t⟩
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849t.values = true := by
  decide +kernel
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 5237283297
noncomputable def c2850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00ff3cbf3233cbc3ecccb0c10ccbccc00c0ccc0304f32
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2850t⟩
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850t.values = true := by
  decide +kernel
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 5301283297
noncomputable def c2851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c304032c0c800100c0cccf3300c1
noncomputable def c2851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff3cbc3e000ff320ccb3323cc8cf2
noncomputable def c2851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2851tl c2851tr
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2851t⟩
theorem c2851tl_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tl.values = true := by
  decide +kernel
theorem c2851tr_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tr.values = true := by
  decide +kernel
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2851tl c2851tr (by decide +kernel) c2851tl_closed c2851tr_closed
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 5365283297
noncomputable def c2852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c803230c80c100c0cccf3330c1
noncomputable def c2852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fc3e000ccf2ccc8f32fccbcf2
noncomputable def c2852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2852tl c2852tr
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2852t⟩
theorem c2852tl_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852tl.values = true := by
  decide +kernel
theorem c2852tr_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852tr.values = true := by
  decide +kernel
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2852tl c2852tr (by decide +kernel) c2852tl_closed c2852tr_closed
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 5557283297
noncomputable def c2853tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e88eebb80efa23baee00029aecbb8000a23b2ee03d308ecbb80f4c6bb2ee0000ecbae910003f64ba4401dfd92e9100007597a1c000000006000007597180000e002e91007a0008ee0
noncomputable def c2853tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e3d65d638003800389200012eb0e08000006438200017190e08078800058e01dfdd75944000765d651000fdd7594400032e32013be9aeebb800000003201000e047594407a765df61
noncomputable def c2853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32862088928) c2853tll c2853tlr
noncomputable def c2853trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e88ecb0bcefa23b2c2f3d30000100cef8ebb25f601dfd9763e807a0000c2f3be28ec97d8003cbbe7d201e28ec97d8003f65d8b200008eb2e780006bacb9e000faeb2ef8078ebb25f6
noncomputable def c2853trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x29aeb317cf4c6bacc5f00288eb317cf4c775dd4b7d31dd7752cf4c23acc5f3d30047752c14c775d933a631dd764cc14c011d9333be9aecb0bc07a7597c2fa63004764cdf4c011dd4b
noncomputable def c2853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32862055471) c2853trl c2853trr
noncomputable def c2853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 992884882) c2853tl c2853tr
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x3baef65d023baee91dd7597d7648ecb5d623ac0010cb8c0018000), (unpackWindows 7 3 5 0x7a60efa00f4002803bc0038000), c2853t⟩
theorem c2853tll_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tll.values = true := by
  decide +kernel
theorem c2853tlr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tlr.values = true := by
  decide +kernel
theorem c2853tl_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32862088928) c2853tll c2853tlr (by decide +kernel) c2853tll_closed c2853tlr_closed
theorem c2853trl_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853trl.values = true := by
  decide +kernel
theorem c2853trr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853trr.values = true := by
  decide +kernel
theorem c2853tr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32862055471) c2853trl c2853trr (by decide +kernel) c2853trl_closed c2853trr_closed
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 992884882) c2853tl c2853tr (by decide +kernel) c2853tl_closed c2853tr_closed
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 5621283297
noncomputable def c2854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0c100cb032000700100c0cccf3300c1
noncomputable def c2854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff3cbc3e000ff320ccb3323cc8cf2
noncomputable def c2854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2854tl c2854tr
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2854t⟩
theorem c2854tl_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854tl.values = true := by
  decide +kernel
theorem c2854tr_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854tr.values = true := by
  decide +kernel
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2854tl c2854tr (by decide +kernel) c2854tl_closed c2854tr_closed
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 6197283297
noncomputable def c2855tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1d145f54b593114517d52d64c6a344024b593166a30092d64c00745f54b593074510092d64c45144024b593000070002d64c0000000000c0000007ce6430000744024b593234510092d64c
noncomputable def c2855tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x2359a00025f700000000031005a70c00025f701d66800097dc1159a00025f701d66897d57da1159a25f55f686a345f54b593000073992d64c0075800097da2359a25f55f68
noncomputable def c2855tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 620474552997452) c2855tlll c2855tllr
noncomputable def c2855tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x8d159f55f81a5a8d67d57e06900759f55f81a474567d57e06945159f55f81a514560097e0698d158025f81a401d60097e06959a70025f80c400070097ce591d158025f81a5a8d60097e069
noncomputable def c2855tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1145125f8115a8d14497e04568000725f8115a0074497e04568745125f8115a0001c00034c4800073990d3120000190c41c0801d300000b0e0074df3992c38000025f3991e
noncomputable def c2855tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3213058) c2855tlrl c2855tlrr
noncomputable def c2855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 965788673) c2855tll c2855tlr
noncomputable def c2855trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x8d66897e08dc8745300024b7e59a8d57e04568759a25f823724566897e08dc9145155f8115a8d14557e0456801d155f8115a59a8c97e04568000755f8115a1d14557e04569a8d155f8115a
noncomputable def c2855trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1a8d10097d38259a8c025f4e0874510097d38245144025f4e0a34510097d3824514c97d52dfa345325f54b7e8d14c00092df9a8d300024b7e1d14c97d52df801d10097d382
noncomputable def c2855trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 303821691702142) c2855trll c2855trlr
noncomputable def c2855trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x2359a00001c2700758000068bd669c0000090369c300000709d159a00001c276a345f55f4e08759a000009031d145f55f4e0914517d57d3828d145f55f4e09c31c00000903
noncomputable def c2855trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x759a25f39a6759a70000931fc01d67ce65a2f59a68025f54ed159a0097dc571d15897d568bd145625f55a2f45158000968be345600025a2f6a358000968be345625f55a2f
noncomputable def c2855trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127912716163631) c2855trrl c2855trrr
noncomputable def c2855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1999262700418) c2855trl c2855trr
noncomputable def c2855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 467091215356250) c2855tl c2855tr
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x1f55f0097df39925f5497ce00024e6430000c0000), (unpackWindows 18 3 6 0x59a8d669c8d669159a1d669a8d68d15914561d15801d66a346345145144745100745a70c0001c0000), c2855t⟩
theorem c2855tlll_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855tlll.values = true := by
  decide +kernel
theorem c2855tllr_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855tllr.values = true := by
  decide +kernel
theorem c2855tll_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 620474552997452) c2855tlll c2855tllr (by decide +kernel) c2855tlll_closed c2855tllr_closed
theorem c2855tlrl_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855tlrl.values = true := by
  decide +kernel
theorem c2855tlrr_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855tlrr.values = true := by
  decide +kernel
theorem c2855tlr_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3213058) c2855tlrl c2855tlrr (by decide +kernel) c2855tlrl_closed c2855tlrr_closed
theorem c2855tl_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 965788673) c2855tll c2855tlr (by decide +kernel) c2855tll_closed c2855tlr_closed
theorem c2855trll_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855trll.values = true := by
  decide +kernel
theorem c2855trlr_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855trlr.values = true := by
  decide +kernel
theorem c2855trl_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 303821691702142) c2855trll c2855trlr (by decide +kernel) c2855trll_closed c2855trlr_closed
theorem c2855trrl_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855trrl.values = true := by
  decide +kernel
theorem c2855trrr_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855trrr.values = true := by
  decide +kernel
theorem c2855trr_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127912716163631) c2855trrl c2855trrr (by decide +kernel) c2855trrl_closed c2855trrr_closed
theorem c2855tr_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1999262700418) c2855trl c2855trr (by decide +kernel) c2855trl_closed c2855trr_closed
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 467091215356250) c2855tl c2855tr (by decide +kernel) c2855tl_closed c2855tr_closed
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 6261283297
noncomputable def c2856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf00ff3cbf3233cbc3ecccb0c10ccbccc00c0ccc0304f32
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2856t⟩
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856t.values = true := by
  decide +kernel
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
noncomputable def c2857M : Machine 4 := unpackMachine4 7733331297
noncomputable def c2857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f30f33cbc3efcf80c1033433000c0c303330332
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2857t⟩
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857t.values = true := by
  decide +kernel
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 9013283297
noncomputable def c2858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80c10f043323f30c0100c00f03330f01
noncomputable def c2858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33fcfe00fbc3efcfbffe
noncomputable def c2858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2858tl c2858tr
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2858t⟩
theorem c2858tl_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tl.values = true := by
  decide +kernel
theorem c2858tr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tr.values = true := by
  decide +kernel
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2858tl c2858tr (by decide +kernel) c2858tl_closed c2858tr_closed
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 11637283297
noncomputable def c2859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc10cc8cc13f300c10f070f0cfc333000c303003c0ccc
noncomputable def c2859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf3c0f00fcc3fcfefff833e3fcbc3efcf8c03
noncomputable def c2859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2859tl c2859tr
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2859t⟩
theorem c2859tl_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859tl.values = true := by
  decide +kernel
theorem c2859tr_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859tr.values = true := by
  decide +kernel
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2859tl c2859tr (by decide +kernel) c2859tl_closed c2859tr_closed
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 11957283297
noncomputable def c2860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc3e000cc03030433200c000c3330cf2
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2860t⟩
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860t.values = true := by
  decide +kernel
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 12085283297
noncomputable def c2861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf833233c8ff23f300c100c00f033303c1
noncomputable def c2861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33cc03fcfbcfefff8f03
noncomputable def c2861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2861tl c2861tr
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2861t⟩
theorem c2861tl_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861tl.values = true := by
  decide +kernel
theorem c2861tr_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861tr.values = true := by
  decide +kernel
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2861tl c2861tr (by decide +kernel) c2861tl_closed c2861tr_closed
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 12341283297
noncomputable def c2862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc833233c83c10307cc1ff04f013007c01333003003c00cc3f33f01
noncomputable def c2862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfc03cf33003c30f00cfcfefff8f3e30fbc3efcf8c33
noncomputable def c2862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2862tl c2862tr
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2862t⟩
theorem c2862tl_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tl.values = true := by
  decide +kernel
theorem c2862tr_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tr.values = true := by
  decide +kernel
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2862tl c2862tr (by decide +kernel) c2862tl_closed c2862tr_closed
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 12597283297
noncomputable def c2863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2f0f83c10cc8cf23330fcc00c00f003300c1
noncomputable def c2863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f00f0c3f30f30ccf33f3fbffe00cc00f
noncomputable def c2863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2863tl c2863tr
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2863t⟩
theorem c2863tl_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863tl.values = true := by
  decide +kernel
theorem c2863tr_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863tr.values = true := by
  decide +kernel
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2863tl c2863tr (by decide +kernel) c2863tl_closed c2863tr_closed
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 12725283297
noncomputable def c2864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f833233c8ff23f300c100c03f033303c1
noncomputable def c2864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33cc3303fbcfefff8f33
noncomputable def c2864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2864tl c2864tr
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2864t⟩
theorem c2864tl_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tl.values = true := by
  decide +kernel
theorem c2864tr_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tr.values = true := by
  decide +kernel
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2864tl c2864tr (by decide +kernel) c2864tl_closed c2864tr_closed
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 14133299297
noncomputable def c2865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd00cb0c100340cdf33000100c0c3033300c1
noncomputable def c2865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccf2f3cbc3eccc8f3230cbc320ccbf32
noncomputable def c2865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2865tl c2865tr
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2865t⟩
theorem c2865tl_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tl.values = true := by
  decide +kernel
theorem c2865tr_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tr.values = true := by
  decide +kernel
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2865tl c2865tr (by decide +kernel) c2865tl_closed c2865tr_closed
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 14133315297
noncomputable def c2866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10337ccc00c0c3033300c1
noncomputable def c2866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc3e00fccf2ccc8f32fccbcf2
noncomputable def c2866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2866tl c2866tr
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2866t⟩
theorem c2866tl_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tl.values = true := by
  decide +kernel
theorem c2866tr_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tr.values = true := by
  decide +kernel
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2866tl c2866tr (by decide +kernel) c2866tl_closed c2866tr_closed
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 14133331297
noncomputable def c2867tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc10330430ccccfc33ff00f3303f30cc3c00330000c330300ccc33cf0
noncomputable def c2867tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cfccf3f3ccf8ff3e300fc30f20f3c8cfcd03334c3cd00cc8f03e
noncomputable def c2867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2867tl c2867tr
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2867t⟩
theorem c2867tl_closed : every (GhostNGram.checkLocal c2867M c2867S 2) c2867tl.values = true := by
  decide +kernel
theorem c2867tr_closed : every (GhostNGram.checkLocal c2867M c2867S 2) c2867tr.values = true := by
  decide +kernel
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 2) c2867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2867tl c2867tr (by decide +kernel) c2867tl_closed c2867tr_closed
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 14133347297
noncomputable def c2868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffcf2f0fbf32ccc8f3233cb0cdc3040cdf33003030c0ccc0304332
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2868t⟩
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868t.values = true := by
  decide +kernel
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 14133379297
noncomputable def c2869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d03f7c0103070c1c330ccc00c0c300333ccc
noncomputable def c2869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc3ef0f803ffcc8cf20ccb3323ccbcf2
noncomputable def c2869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2869tl c2869tr
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2869t⟩
theorem c2869tl_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869tl.values = true := by
  decide +kernel
theorem c2869tr_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869tr.values = true := by
  decide +kernel
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2869tl c2869tr (by decide +kernel) c2869tl_closed c2869tr_closed
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 14133387297
noncomputable def c2870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdc330ccc00c0c300333ccc
noncomputable def c2870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30fbc3e00fccf2ccc8f32fccbcf2
noncomputable def c2870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2870tl c2870tr
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2870t⟩
theorem c2870tl_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tl.values = true := by
  decide +kernel
theorem c2870tr_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tr.values = true := by
  decide +kernel
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2870tl c2870tr (by decide +kernel) c2870tl_closed c2870tr_closed
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 14133395297
noncomputable def c2871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70c103f70fd3333ccc00c0c30f0c00c1
noncomputable def c2871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3ec0fcc3ffcc8cf20ccb3323ccbcf2
noncomputable def c2871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2871tl c2871tr
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2871t⟩
theorem c2871tl_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tl.values = true := by
  decide +kernel
theorem c2871tr_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tr.values = true := by
  decide +kernel
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2871tl c2871tr (by decide +kernel) c2871tl_closed c2871tr_closed
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 14133411297
noncomputable def c2872tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f05e5b96c03caf96e5b0170580796c0bc1601e5b01705e5b96c0000196d4600003800993c0000000060170580001803cae0000600003b6a993c
noncomputable def c2872tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc806f058f2d8645c16dcb6192f05b72d8645c16000e192f058003864000f96e5b20f2b8f2d8543caedcb61517058f2d864
noncomputable def c2872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940021448) c2872tll c2872tlr
noncomputable def c2872trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6438200015190e0a578372dcad01e4000f374079372dcdd82e03cb72b65780f2dcad00003cb6a74000372da9d82e0000f2b60b8372dcad
noncomputable def c2872trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x95e196e56de0b800795b795e001e56de0b865b95b782e0000163c0790000ba701df96d52380038003792000eda8de4807965b5ba7
noncomputable def c2872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078038158) c2872trl c2872trr
noncomputable def c2872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57291265) c2872tl c2872tr
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcb7201e72dab72d1e5ada8c0018000), (unpackWindows 8 3 5 0x3cae03ca5784170bc16b82c0038000), c2872t⟩
theorem c2872tll_closed : every (GhostNGram.checkLocal c2872M c2872S 2) c2872tll.values = true := by
  decide +kernel
theorem c2872tlr_closed : every (GhostNGram.checkLocal c2872M c2872S 2) c2872tlr.values = true := by
  decide +kernel
theorem c2872tl_closed : every (GhostNGram.checkLocal c2872M c2872S 2) c2872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940021448) c2872tll c2872tlr (by decide +kernel) c2872tll_closed c2872tlr_closed
theorem c2872trl_closed : every (GhostNGram.checkLocal c2872M c2872S 2) c2872trl.values = true := by
  decide +kernel
theorem c2872trr_closed : every (GhostNGram.checkLocal c2872M c2872S 2) c2872trr.values = true := by
  decide +kernel
theorem c2872tr_closed : every (GhostNGram.checkLocal c2872M c2872S 2) c2872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078038158) c2872trl c2872trr (by decide +kernel) c2872trl_closed c2872trr_closed
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 2) c2872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57291265) c2872tl c2872tr (by decide +kernel) c2872tl_closed c2872tr_closed
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 15413291297
noncomputable def c2873tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3800bb4c000f0faed32ddd000f7c0b77407bdf02ddd3def7c00030027d0d000c3e9f4340000000060000c021f6a00030f87da82ddd00007c0
noncomputable def c2873tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x43eda613dba003e9a708e800f851c23a07be14708ebdef851c23a000204400013edc1d000efa7db60f6e80002010000000c80400053edc1d
noncomputable def c2873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940177112) c2873tll c2873tlr
noncomputable def c2873trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79be1f5b6000f0fb6748079800058e000e000e648079821f5b63dbaf7c35f400000643823dbaf7be9a4f6e8010d7d3dba07c35f40007db4382
noncomputable def c2873trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18401f4eff0610f7d3bfc07b021feaf01ecf87fabc1840004eff01ec07d3fd807b3df4ff606100043fd818401f0ff60610f7c3fd807b0000eaf
noncomputable def c2873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33017581558) c2873trl c2873trr
noncomputable def c2873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1060456299113) c2873tl c2873tr
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x7d3ef87c10f809f7be807d1ef801f00020f7bc0f7800f87da00100018000), (unpackWindows 6 3 5 0xf6e801801ec0c200038000), c2873t⟩
theorem c2873tll_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873tll.values = true := by
  decide +kernel
theorem c2873tlr_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873tlr.values = true := by
  decide +kernel
theorem c2873tl_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940177112) c2873tll c2873tlr (by decide +kernel) c2873tll_closed c2873tlr_closed
theorem c2873trl_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873trl.values = true := by
  decide +kernel
theorem c2873trr_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873trr.values = true := by
  decide +kernel
theorem c2873tr_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33017581558) c2873trl c2873trr (by decide +kernel) c2873trl_closed c2873trr_closed
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1060456299113) c2873tl c2873tr (by decide +kernel) c2873tl_closed c2873tr_closed
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 15413331297
noncomputable def c2874tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf073001003040cc10f3c030cc000c00f300c3c03ccc
noncomputable def c2874tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f33cf8ff3e300fcc03e00cc830f20f3c8f03e
noncomputable def c2874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2874tl c2874tr
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c2874t⟩
theorem c2874tl_closed : every (GhostNGram.checkLocal c2874M c2874S 2) c2874tl.values = true := by
  decide +kernel
theorem c2874tr_closed : every (GhostNGram.checkLocal c2874M c2874S 2) c2874tr.values = true := by
  decide +kernel
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 2) c2874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2874tl c2874tr (by decide +kernel) c2874tl_closed c2874tr_closed
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 15413371297
noncomputable def c2875t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03e300fc03320c3c8c03ecc00400c1000c030f00c33003fd
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2875t⟩
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 2) c2875t.values = true := by
  decide +kernel
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 18101283297
noncomputable def c2876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb0c130cb00100c0cccf3300c1
noncomputable def c2876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc3e300ccf2ccc8f32fccbcf2
noncomputable def c2876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2876tl c2876tr
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2876t⟩
theorem c2876tl_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tl.values = true := by
  decide +kernel
theorem c2876tr_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tr.values = true := by
  decide +kernel
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2876tl c2876tr (by decide +kernel) c2876tl_closed c2876tr_closed
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 18165283297
noncomputable def c2877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb03230c80c100c0cccf3330c1
noncomputable def c2877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc3e300ccf2ccc8f32fccbcf2
noncomputable def c2877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2877tl c2877tr
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2877t⟩
theorem c2877tl_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877tl.values = true := by
  decide +kernel
theorem c2877tr_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877tr.values = true := by
  decide +kernel
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2877tl c2877tr (by decide +kernel) c2877tl_closed c2877tr_closed
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 18741283297
noncomputable def c2878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f0040c1c304ccc00c00ccc333ccc
noncomputable def c2878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff0f8c3300ffcf23ccbf3233c8c3e
noncomputable def c2878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2878tl c2878tr
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2878t⟩
theorem c2878tl_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878tl.values = true := by
  decide +kernel
theorem c2878tr_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878tr.values = true := by
  decide +kernel
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2878tl c2878tr (by decide +kernel) c2878tl_closed c2878tr_closed
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 20533291297
noncomputable def c2879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf043cd0f30fcc0304ff00330cf000c00f00fc0ccc
noncomputable def c2879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0fff3fbffe33c8ff2f0f803f
noncomputable def c2879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2879tl c2879tr
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2879t⟩
theorem c2879tl_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tl.values = true := by
  decide +kernel
theorem c2879tr_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tr.values = true := by
  decide +kernel
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2879tl c2879tr (by decide +kernel) c2879tl_closed c2879tr_closed
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 20533331297
noncomputable def c2880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323f300c10f34ff000c033033c0ccc
noncomputable def c2880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ffcfe3fcbc3efcfbffe
noncomputable def c2880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2880tl c2880tr
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2880t⟩
theorem c2880tl_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880tl.values = true := by
  decide +kernel
theorem c2880tr_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880tr.values = true := by
  decide +kernel
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2880tl c2880tr (by decide +kernel) c2880tl_closed c2880tr_closed
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 20533371297
noncomputable def c2881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0cc8cf2f0f80c100c0cf033303fd
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2881t⟩
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  decide +kernel
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 21813283297
noncomputable def c2882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83c13f043323f300c100c00f03330cc1
noncomputable def c2882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ffcfef0f833efcfbffe
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2882t⟩
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tl.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tr.values = true := by
  decide +kernel
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 24437283297
noncomputable def c2883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0c10ccbccc00c300c33300c1
noncomputable def c2883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30fc3efcc8cf2f3c8003
noncomputable def c2883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2883tl c2883tr
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2883t⟩
theorem c2883tl_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tl.values = true := by
  decide +kernel
theorem c2883tr_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tr.values = true := by
  decide +kernel
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2883tl c2883tr (by decide +kernel) c2883tl_closed c2883tr_closed
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 24757283297
noncomputable def c2884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303fccfc0c3f0fbf3e330c0c10cc830c00c03303330cf2
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2884t⟩
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  decide +kernel
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 24885283297
noncomputable def c2885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f833233c8ff23f300c100c00f033303c1
noncomputable def c2885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3fccc3fcfbcfefff8fc3
noncomputable def c2885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2885tl c2885tr
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2885t⟩
theorem c2885tl_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885tl.values = true := by
  decide +kernel
theorem c2885tr_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885tr.values = true := by
  decide +kernel
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2885tl c2885tr (by decide +kernel) c2885tl_closed c2885tr_closed
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 25397283297
noncomputable def c2886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc83c10cc8cf20f30fcc00c03f033300c1
noncomputable def c2886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0fccff3f3fbffe33cf03f
noncomputable def c2886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2886tl c2886tr
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2886t⟩
theorem c2886tl_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tl.values = true := by
  decide +kernel
theorem c2886tr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tr.values = true := by
  decide +kernel
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2886tl c2886tr (by decide +kernel) c2886tl_closed c2886tr_closed
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 25525283297
noncomputable def c2887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20f0433233c8fcc00c03f033300c1
noncomputable def c2887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fccf3f3f83fefff8ff3
noncomputable def c2887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2887tl c2887tr
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2887t⟩
theorem c2887tl_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tl.values = true := by
  decide +kernel
theorem c2887tr_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tr.values = true := by
  decide +kernel
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2887tl c2887tr (by decide +kernel) c2887tl_closed c2887tr_closed
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 53283337
noncomputable def c2888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf8cf2f0f80c100c030c3330332
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2888t⟩
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  decide +kernel
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 117315357
noncomputable def c2889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0dc30430dcc34001c004ccc00c000cf3300c1
noncomputable def c2889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c333cbcf2f0fb3323ccbc32c0c8c320ccbf32
noncomputable def c2889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2889tl c2889tr
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2889t⟩
theorem c2889tl_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tl.values = true := by
  decide +kernel
theorem c2889tr_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tr.values = true := by
  decide +kernel
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2889tl c2889tr (by decide +kernel) c2889tl_closed c2889tr_closed
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 181315357
noncomputable def c2890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc340320c3730d3c340c1c307ccc00c0ccc000400d
noncomputable def c2890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3f3cbc3e000cf32fcc833230cbc32ccc8cf2
noncomputable def c2890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2890tl c2890tr
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2890t⟩
theorem c2890tl_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890tl.values = true := by
  decide +kernel
theorem c2890tr_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890tr.values = true := by
  decide +kernel
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2890tl c2890tr (by decide +kernel) c2890tl_closed c2890tr_closed
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 245315357
noncomputable def c2891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203043c10c34ccc00c00f00fc0fcc
noncomputable def c2891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ffbffe030c0fe3fc803ef0fbcfe
noncomputable def c2891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2891tl c2891tr
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2891t⟩
theorem c2891tl_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tl.values = true := by
  decide +kernel
theorem c2891tr_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tr.values = true := by
  decide +kernel
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2891tl c2891tr (by decide +kernel) c2891tl_closed c2891tr_closed
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 437315357
noncomputable def c2892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccf2f0fbf3e030430d00c03303330332
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2892t⟩
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  decide +kernel
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 501315357
noncomputable def c2893tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04fccff30ccc00c00f00333ccc
noncomputable def c2893tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbf0d00c830dfc040c10f04f0d
noncomputable def c2893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c2893tll c2893tlr
noncomputable def c2893trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8ff2ffc8cf20cc8f32fccbcf2
noncomputable def c2893trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f0c30f0fffef0fbf3ef3f80c3
noncomputable def c2893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2893trl c2893trr
noncomputable def c2893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2893tl c2893tr
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2893t⟩
theorem c2893tll_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tll.values = true := by
  decide +kernel
theorem c2893tlr_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tlr.values = true := by
  decide +kernel
theorem c2893tl_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c2893tll c2893tlr (by decide +kernel) c2893tll_closed c2893tlr_closed
theorem c2893trl_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893trl.values = true := by
  decide +kernel
theorem c2893trr_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893trr.values = true := by
  decide +kernel
theorem c2893tr_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2893trl c2893trr (by decide +kernel) c2893trl_closed c2893trr_closed
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2893tl c2893tr (by decide +kernel) c2893tl_closed c2893tr_closed
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 565315357
noncomputable def c2894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccf2f0f830d00c0ccc0304332
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2894t⟩
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894t.values = true := by
  decide +kernel
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 629315357
noncomputable def c2895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303030fc3efcf80030c3433200c0ccc0304cf2
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2895t⟩
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  decide +kernel
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 885315357
noncomputable def c2896tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cc00c0403cc30f3033cc3033030cc000c000f000330f0cc
noncomputable def c2896tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3320ccc80f0d0fc340c3200f04030d03c043f0100304330d
noncomputable def c2896tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c2896tll c2896tlr
noncomputable def c2896trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3e0f0fb303e3c0fbf03e0cfc8f3f20fcc830f23c3c8303e
noncomputable def c2896trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcc00f3303cc03f3cc3f8f0fe3f0fbfc3e0c3fbf0fe
noncomputable def c2896tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212030) c2896trl c2896trr
noncomputable def c2896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c2896tl c2896tr
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0x3c3300), c2896t⟩
theorem c2896tll_closed : every (GhostNGram.checkLocal c2896M c2896S 2) c2896tll.values = true := by
  decide +kernel
theorem c2896tlr_closed : every (GhostNGram.checkLocal c2896M c2896S 2) c2896tlr.values = true := by
  decide +kernel
theorem c2896tl_closed : every (GhostNGram.checkLocal c2896M c2896S 2) c2896tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c2896tll c2896tlr (by decide +kernel) c2896tll_closed c2896tlr_closed
theorem c2896trl_closed : every (GhostNGram.checkLocal c2896M c2896S 2) c2896trl.values = true := by
  decide +kernel
theorem c2896trr_closed : every (GhostNGram.checkLocal c2896M c2896S 2) c2896trr.values = true := by
  decide +kernel
theorem c2896tr_closed : every (GhostNGram.checkLocal c2896M c2896S 2) c2896tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212030) c2896trl c2896trr (by decide +kernel) c2896trl_closed c2896trr_closed
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 2) c2896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c2896tl c2896tr (by decide +kernel) c2896tl_closed c2896tr_closed
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 1077315357
noncomputable def c2897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fff80f3f0f8cf23fcbcfe0c340c10f04ccc00c03f03f30332
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2897t⟩
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  decide +kernel
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 1141315357
noncomputable def c2898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f3f3f8ff2f0fbffe0cc83c10c34fcc00c0ccc0304cf2
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2898t⟩
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  decide +kernel
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 1205315357
noncomputable def c2899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccbc320cc80323c37f0d30c80c1ff303010f300303333ccc3f3030d
noncomputable def c2899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3c3cc3f3fffbcfe3ff80f3fcfbff2f0f83f233cbcf23fc8cfe
noncomputable def c2899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2899tl c2899tr
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2899t⟩
theorem c2899tl_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tl.values = true := by
  decide +kernel
theorem c2899tr_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tr.values = true := by
  decide +kernel
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2899tl c2899tr (by decide +kernel) c2899tl_closed c2899tr_closed
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 1269315357
noncomputable def c2900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcfcfe3fcbc3efff830d0cc8fcc00c0ccc0304cf2
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2900t⟩
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  decide +kernel
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 117355357
noncomputable def c2901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf2f0fbf3e030430d00c03303330332
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2901t⟩
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  decide +kernel
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 245355357
noncomputable def c2902t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c30f23c0f8030d000c030cc003040332
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2902t⟩
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 2) c2902t.values = true := by
  decide +kernel
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 437355357
noncomputable def c2903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cbc3efcf830d00c0ccc0304332
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2903t⟩
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  decide +kernel
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 629355357
noncomputable def c2904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cbc3efcf830d00c0ccc0304332
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2904t⟩
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  decide +kernel
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 757355357
noncomputable def c2905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334fcc030430d33c0ff000c0c303cc0ccc
noncomputable def c2905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f3fbffe00cfc3e0cc8cf23fcbf3e
noncomputable def c2905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2905tl c2905tr
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2905t⟩
theorem c2905tl_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905tl.values = true := by
  decide +kernel
theorem c2905tr_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905tr.values = true := by
  decide +kernel
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2905tl c2905tr (by decide +kernel) c2905tl_closed c2905tr_closed
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 821355357
noncomputable def c2906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d3c040c10f04fcc00c00f03330c01
noncomputable def c2906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfefffbc3e33c8ff200fbf3e
noncomputable def c2906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2906tl c2906tr
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2906t⟩
theorem c2906tl_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tl.values = true := by
  decide +kernel
theorem c2906tr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tr.values = true := by
  decide +kernel
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2906tl c2906tr (by decide +kernel) c2906tl_closed c2906tr_closed
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 1077355357
noncomputable def c2907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3fbffef0f8cf23fcbf3e0c340c10f04ccc00c00f03f30332
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2907t⟩
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  decide +kernel
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 1141355357
noncomputable def c2908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333cbc3efcf830d00c0ccc0304332
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2908t⟩
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  decide +kernel
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 1269355357
noncomputable def c2909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cc0f3f3fbc3efcfbffe33c830d0cc8fcc00c0ccc0304ff2
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2909t⟩
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  decide +kernel
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 117395357
noncomputable def c2910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0103073cc3f30c01cc330cc00c00f0c030ccc
noncomputable def c2910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0ff3ef3fbffe3fc803e0cf433233cbc3e
noncomputable def c2910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2910tl c2910tr
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2910t⟩
theorem c2910tl_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tl.values = true := by
  decide +kernel
theorem c2910tr_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tr.values = true := by
  decide +kernel
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2910tl c2910tr (by decide +kernel) c2910tl_closed c2910tr_closed
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 181395357
noncomputable def c2911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf703d0cf733dc0040c100c0cccf3330c1
noncomputable def c2911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fcf2f0f8c033ccbf32f0c8332ccc8cf2
noncomputable def c2911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2911tl c2911tr
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2911t⟩
theorem c2911tl_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tl.values = true := by
  decide +kernel
theorem c2911tr_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tr.values = true := by
  decide +kernel
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2911tl c2911tr (by decide +kernel) c2911tl_closed c2911tr_closed
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 437395357
noncomputable def c2912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf7c3d0cf403d00040c130f4ccc3c33f0cf0300300030c0c0c33ccc
noncomputable def c2912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff03330fc03fcf8c033c0fcf2fcc8cf20cc803230cbc323ccbc3e
noncomputable def c2912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2912tl c2912tr
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2912t⟩
theorem c2912tl_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tl.values = true := by
  decide +kernel
theorem c2912tr_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tr.values = true := by
  decide +kernel
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2912tl c2912tr (by decide +kernel) c2912tl_closed c2912tr_closed
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 501395357
noncomputable def c2913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330ccf2f0f833d00c0ccc0304332
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2913t⟩
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  decide +kernel
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 565395357
noncomputable def c2914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83c10cf4fcc00c00f033300c1
noncomputable def c2914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0fffe330ff3e3fcbc3e0cfbcfe
noncomputable def c2914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2914tl c2914tr
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2914t⟩
theorem c2914tl_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tl.values = true := by
  decide +kernel
theorem c2914tr_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tr.values = true := by
  decide +kernel
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2914tl c2914tr (by decide +kernel) c2914tl_closed c2914tr_closed
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 821395357
noncomputable def c2915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf40320cf7cc1f0f4f3dfc07c010c04ccc00c00ccf3300c1
noncomputable def c2915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f0ccf3efcfbf3330f8cf2f3c8f32f0c8332fccbc3e
noncomputable def c2915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2915tl c2915tr
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2915t⟩
theorem c2915tl_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tl.values = true := by
  decide +kernel
theorem c2915tr_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tr.values = true := by
  decide +kernel
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2915tl c2915tr (by decide +kernel) c2915tl_closed c2915tr_closed
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 885395357
noncomputable def c2916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cccf2f0f833d00c0ccc0304332
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2916t⟩
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  decide +kernel
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 1077395357
noncomputable def c2917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc32fcf433d3cf40320c04fccff33ccc00c0ccc0f300c1
noncomputable def c2917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cfcfefffbcf3f0f8ff2ffc8cf23ccbf32f3cbf3e
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2917t⟩
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tl.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tr.values = true := by
  decide +kernel
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
