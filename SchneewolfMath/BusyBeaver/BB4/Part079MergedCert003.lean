import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c2886M : Machine 4 := unpackMachine4 20610311587
noncomputable def c2886tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30310cc4ffcfff003133f3cfc00003c003f03fc
noncomputable def c2886tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83cdcf34c32cc340cdc3c73f1c0370cd
noncomputable def c2886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c2886tll c2886tlr
noncomputable def c2886trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fff2f00ff0333cbcf23ccbf3203c8ff2
noncomputable def c2886trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fcf3f3f0ffc330fff3f
noncomputable def c2886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c2886trl c2886trr
noncomputable def c2886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2886tl c2886tr
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2886t⟩
theorem c2886tll_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tll.values = true := by
  decide +kernel
theorem c2886tlr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tlr.values = true := by
  decide +kernel
theorem c2886tl_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c2886tll c2886tlr (by decide +kernel) c2886tll_closed c2886tlr_closed
theorem c2886trl_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886trl.values = true := by
  decide +kernel
theorem c2886trr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886trr.values = true := by
  decide +kernel
theorem c2886tr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c2886trl c2886trr (by decide +kernel) c2886trl_closed c2886trr_closed
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2886tl c2886tr (by decide +kernel) c2886tl_closed c2886tr_closed
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 20610359587
noncomputable def c2887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03c83c300c400003f00fd
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2887t⟩
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  decide +kernel
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 20683847587
noncomputable def c2888t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c303f003383003cc00cc032003c800310000000fc000c8000e
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2888t⟩
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 2) c2888t.values = true := by
  decide +kernel
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 20687047587
noncomputable def c2889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f0f0c03f30fc33103c80fc00000c000c40ce
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2889t⟩
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889t.values = true := by
  decide +kernel
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 20699847587
noncomputable def c2890t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fc30c300f0f30033003800ce3c00c03320c0cb3032300c80000003f00031f00c800f2
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c2890t⟩
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890t.values = true := by
  decide +kernel
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 20703047587
noncomputable def c2891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3030f0c0f200000fc00c40ce
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2891t⟩
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  decide +kernel
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 20709447587
noncomputable def c2892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4cfc3ff0f3c00003c030f00fc
noncomputable def c2892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f03fc3c303c80fe0ff8c3f
noncomputable def c2892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2892tl c2892tr
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2892t⟩
theorem c2892tl_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tl.values = true := by
  decide +kernel
theorem c2892tr_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tr.values = true := by
  decide +kernel
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2892tl c2892tr (by decide +kernel) c2892tl_closed c2892tr_closed
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 20715847587
noncomputable def c2893t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c30c0ff30030c0f800fefc00fc0323c0c800310000000fc300c800f2
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2893t⟩
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 2) c2893t.values = true := by
  decide +kernel
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 20719047587
noncomputable def c2894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f83c300c400003f00f2
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2894t⟩
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894t.values = true := by
  decide +kernel
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 21035847587
noncomputable def c2895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc83310cc80f233f0ffc00003c003f0031
noncomputable def c2895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3ff3fc3ff30ffc3f330c3c33f0cf3f
noncomputable def c2895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2895tl c2895tr
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2895t⟩
theorem c2895tl_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tl.values = true := by
  decide +kernel
theorem c2895tr_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tr.values = true := by
  decide +kernel
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2895tl c2895tr (by decide +kernel) c2895tl_closed c2895tr_closed
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 21250263587
noncomputable def c2896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c334c00df003430cdf03f000310000000fc303f30031
noncomputable def c2896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303f3cfcff3f30c0fc03f3003c8c0f2f03c833f3
noncomputable def c2896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2896tl c2896tr
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c2896t⟩
theorem c2896tl_closed : every (GhostNGram.checkLocal c2896M c2896S 2) c2896tl.values = true := by
  decide +kernel
theorem c2896tr_closed : every (GhostNGram.checkLocal c2896M c2896S 2) c2896tr.values = true := by
  decide +kernel
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 2) c2896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2896tl c2896tr (by decide +kernel) c2896tl_closed c2896tr_closed
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 21250335587
noncomputable def c2897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fccffd03c8c3f00c43fcfff00fc0003c3cf3f0cfd
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2897t⟩
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  decide +kernel
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 21250359587
noncomputable def c2898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd00c433133f4cfc00003c003f0ffc
noncomputable def c2898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffcf3f0fccc3ff0fff3f
noncomputable def c2898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2898tl c2898tr
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2898t⟩
theorem c2898tl_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tl.values = true := by
  decide +kernel
theorem c2898tr_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tr.values = true := by
  decide +kernel
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2898tl c2898tr (by decide +kernel) c2898tl_closed c2898tr_closed
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 21317447587
noncomputable def c2899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c4c31f0c703c000300000f00fc
noncomputable def c2899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33cfcf30fcfccef0380ce33380f3
noncomputable def c2899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2899tl c2899tr
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2899t⟩
theorem c2899tl_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tl.values = true := by
  decide +kernel
theorem c2899tr_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tr.values = true := by
  decide +kernel
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2899tl c2899tr (by decide +kernel) c2899tl_closed c2899tr_closed
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 21323847587
noncomputable def c2900tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003bc0f23003b00f2fc0c800f2303cb0032000c70031303f00000003f300fcf03f0f032
noncomputable def c2900tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303ffcfcc303fccfcfc3f30cfccf3f3c0fcff03300fcff0cecc338f0ce0c0ccc3f3
noncomputable def c2900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2900tl c2900tr
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2900t⟩
theorem c2900tl_closed : every (GhostNGram.checkLocal c2900M c2900S 2) c2900tl.values = true := by
  decide +kernel
theorem c2900tr_closed : every (GhostNGram.checkLocal c2900M c2900S 2) c2900tr.values = true := by
  decide +kernel
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 2) c2900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2900tl c2900tr (by decide +kernel) c2900tl_closed c2900tr_closed
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 21339847587
noncomputable def c2901tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4ffcfff003133f3cfc00003c003f03fc
noncomputable def c2901tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e0038c0ef03bcf2f0cbf3203cbff2
noncomputable def c2901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2901tll c2901tlr
noncomputable def c2901trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc333ccff333f3bfcefc38ccef338c33
noncomputable def c2901trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffcf3fffccc3ff0fff3f
noncomputable def c2901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2901trl c2901trr
noncomputable def c2901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2901tl c2901tr
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2901t⟩
theorem c2901tll_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tll.values = true := by
  decide +kernel
theorem c2901tlr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tlr.values = true := by
  decide +kernel
theorem c2901tl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2901tll c2901tlr (by decide +kernel) c2901tll_closed c2901tlr_closed
theorem c2901trl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901trl.values = true := by
  decide +kernel
theorem c2901trr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901trr.values = true := by
  decide +kernel
theorem c2901tr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2901trl c2901trr (by decide +kernel) c2901trl_closed c2901trr_closed
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2901tl c2901tr (by decide +kernel) c2901tl_closed c2901tr_closed
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 21349447587
noncomputable def c2902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcccfe3ff8c3f00c43fcfff00fc0003c3cf3f00f2
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2902t⟩
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902t.values = true := by
  decide +kernel
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 21355847587
noncomputable def c2903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccfef0cc3f3f0c80f200000fc00c7c3e
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2903t⟩
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  decide +kernel
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 21359047587
noncomputable def c2904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe00c433103c8cfc00003c003f0ffc
noncomputable def c2904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffcf3f0fccc3ff0fff3f
noncomputable def c2904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2904tl c2904tr
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2904t⟩
theorem c2904tl_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tl.values = true := by
  decide +kernel
theorem c2904tr_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tr.values = true := by
  decide +kernel
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2904tl c2904tr (by decide +kernel) c2904tl_closed c2904tr_closed
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 22338255467
noncomputable def c2905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00c0cd000003c00c4c32
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2905t⟩
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  decide +kernel
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 21826311247
noncomputable def c2906tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc8c0cdf03340332000c7003100000c00cf003000cd
noncomputable def c2906tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303f3c30ff0c30c0ffc0f2fccc800f2303c830c3
noncomputable def c2906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c2906tl c2906tr
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c2906t⟩
theorem c2906tl_closed : every (GhostNGram.checkLocal c2906M c2906S 2) c2906tl.values = true := by
  decide +kernel
theorem c2906tr_closed : every (GhostNGram.checkLocal c2906M c2906S 2) c2906tr.values = true := by
  decide +kernel
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 2) c2906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c2906tl c2906tr (by decide +kernel) c2906tl_closed c2906tr_closed
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 21826311287
noncomputable def c2907tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cc83332c0ccbc0cd00cc8c332c0337003100337c00c00000c00c000c4c0cd
noncomputable def c2907tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303fcc0fcf0c30c30f30c3fc30cc0f2f03c800f23cccbf332c03cb0003
noncomputable def c2907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2907tl c2907tr
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2907t⟩
theorem c2907tl_closed : every (GhostNGram.checkLocal c2907M c2907S 2) c2907tl.values = true := by
  decide +kernel
theorem c2907tr_closed : every (GhostNGram.checkLocal c2907M c2907S 2) c2907tr.values = true := by
  decide +kernel
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 2) c2907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2907tl c2907tr (by decide +kernel) c2907tl_closed c2907tr_closed
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 21826311587
noncomputable def c2908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2330c0cd000303c00c4332
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2908t⟩
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  decide +kernel
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 21957511207
noncomputable def c2909tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33343ccd00334033130cc430cd000c40cc0c330000c0000030000c0300c031
noncomputable def c2909tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f3ccfc303f0c30c3cc33c0fcc00e00c380cf2003c830f20f3c8c30e
noncomputable def c2909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2909tl c2909tr
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2909t⟩
theorem c2909tl_closed : every (GhostNGram.checkLocal c2909M c2909S 2) c2909tl.values = true := by
  decide +kernel
theorem c2909tr_closed : every (GhostNGram.checkLocal c2909M c2909S 2) c2909tr.values = true := by
  decide +kernel
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 2) c2909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2909tl c2909tr (by decide +kernel) c2909tl_closed c2909tr_closed
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 21973511207
noncomputable def c2910tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c83032003340032300c8000d300373000000003000000c7c00d
noncomputable def c2910tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c30c0ff30033c00ff003003c8c00e3c0cbf03200cc83003
noncomputable def c2910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2910tl c2910tr
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2910t⟩
theorem c2910tl_closed : every (GhostNGram.checkLocal c2910M c2910S 2) c2910tl.values = true := by
  decide +kernel
theorem c2910tr_closed : every (GhostNGram.checkLocal c2910M c2910S 2) c2910tr.values = true := by
  decide +kernel
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 2) c2910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2910tl c2910tr (by decide +kernel) c2910tl_closed c2910tr_closed
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 21989511207
noncomputable def c2911tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc034c0d00c70310037f003303c000000c003c03cc0
noncomputable def c2911tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32f334032c0c80cdc334f0d0c3730dfc34ccd
noncomputable def c2911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2911tll c2911tlr
noncomputable def c2911trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f833e00fb03e30fb0f233cbf32ccc8f3203cbcf2
noncomputable def c2911trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff30cc3ff0fcf03fc0cc033cfbf3ef00ccc3
noncomputable def c2911tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2911trl c2911trr
noncomputable def c2911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2911tl c2911tr
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2911t⟩
theorem c2911tll_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tll.values = true := by
  decide +kernel
theorem c2911tlr_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tlr.values = true := by
  decide +kernel
theorem c2911tl_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2911tll c2911tlr (by decide +kernel) c2911tll_closed c2911tlr_closed
theorem c2911trl_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911trl.values = true := by
  decide +kernel
theorem c2911trr_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911trr.values = true := by
  decide +kernel
theorem c2911tr_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2911trl c2911trr (by decide +kernel) c2911trl_closed c2911trr_closed
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2911tl c2911tr (by decide +kernel) c2911tl_closed c2911tr_closed
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 22005511207
noncomputable def c2912tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d3f300003100cc4f0c00000000c00c3003cc0
noncomputable def c2912tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f200cc83332003c8cccd00334c0cd033340c32
noncomputable def c2912tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c2912tll c2912tlr
noncomputable def c2912trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303f30f8c33ef0cf80c3e333c8c03ef00f8cc3e
noncomputable def c2912trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333f0f0ff3c3f0ccfc303f3c30c3cc33f30f303f
noncomputable def c2912tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c2912trl c2912trr
noncomputable def c2912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2912tl c2912tr
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c2912t⟩
theorem c2912tll_closed : every (GhostNGram.checkLocal c2912M c2912S 2) c2912tll.values = true := by
  decide +kernel
theorem c2912tlr_closed : every (GhostNGram.checkLocal c2912M c2912S 2) c2912tlr.values = true := by
  decide +kernel
theorem c2912tl_closed : every (GhostNGram.checkLocal c2912M c2912S 2) c2912tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c2912tll c2912tlr (by decide +kernel) c2912tll_closed c2912tlr_closed
theorem c2912trl_closed : every (GhostNGram.checkLocal c2912M c2912S 2) c2912trl.values = true := by
  decide +kernel
theorem c2912trr_closed : every (GhostNGram.checkLocal c2912M c2912S 2) c2912trr.values = true := by
  decide +kernel
theorem c2912tr_closed : every (GhostNGram.checkLocal c2912M c2912S 2) c2912tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c2912trl c2912trr (by decide +kernel) c2912trl_closed c2912trr_closed
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 2) c2912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2912tl c2912tr (by decide +kernel) c2912tl_closed c2912tr_closed
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 22037511207
noncomputable def c2913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c80cd0cc8cf1000030000c4ff1
noncomputable def c2913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffcf3fc3fcc3f330cfc3c0ff33f
noncomputable def c2913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2913tl c2913tr
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2913t⟩
theorem c2913tl_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tl.values = true := by
  decide +kernel
theorem c2913tr_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tr.values = true := by
  decide +kernel
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2913tl c2913tr (by decide +kernel) c2913tl_closed c2913tr_closed
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 22069511207
noncomputable def c2914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23fc40cd0cc833100003c000c4cf1
noncomputable def c2914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffcf3fc3fcc3f330cfc3c0ff33f
noncomputable def c2914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2914tl c2914tr
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2914t⟩
theorem c2914tl_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tl.values = true := by
  decide +kernel
theorem c2914tr_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tr.values = true := by
  decide +kernel
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2914tl c2914tr (by decide +kernel) c2914tl_closed c2914tr_closed
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 22466311327
noncomputable def c2915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc33203c8cf3f030031000000c30300cd
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2915t⟩
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  decide +kernel
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 22466311387
noncomputable def c2916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f233cc0cd0003c0c00c4332
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2916t⟩
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  decide +kernel
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 22466311527
noncomputable def c2917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3f3c00003c0f0f0cfc
noncomputable def c2917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcff330fc0f20cc40cd0cc8cf3
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2917t⟩
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tl.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tr.values = true := by
  decide +kernel
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 22466311587
noncomputable def c2918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3fcc0f233ccc3f0f340310337cfc0003c3cfff0332
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2918t⟩
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  decide +kernel
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 22629511207
noncomputable def c2919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323037c0d03340310000c00f00000d
noncomputable def c2919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30cfc3333ccc3e0cc80f200fbc3e
noncomputable def c2919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2919tl c2919tr
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2919t⟩
theorem c2919tl_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tl.values = true := by
  decide +kernel
theorem c2919tr_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tr.values = true := by
  decide +kernel
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2919tl c2919tr (by decide +kernel) c2919tl_closed c2919tr_closed
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 22661511207
noncomputable def c2920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fc30e33cfc3f0cc80cd333403100000c00cc40f2
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2920t⟩
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  decide +kernel
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 22677511207
noncomputable def c2921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f33ccc3ff0fc33203c80cd0000031333430e
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2921t⟩
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  decide +kernel
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 22709511207
noncomputable def c2922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fc33e33cfc3f0cc80cd333403100000c00cc40f2
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2922t⟩
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  decide +kernel
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 21954319207
noncomputable def c2923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc0cc3f033400000c40f2
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2923t⟩
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  decide +kernel
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 22594319207
noncomputable def c2924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8fcd03c8cf20334ccd000003103c43cd
noncomputable def c2924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cfcf3f0cccc3ff0fff3f
noncomputable def c2924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2924tl c2924tr
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2924t⟩
theorem c2924tl_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924tl.values = true := by
  decide +kernel
theorem c2924tr_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924tr.values = true := by
  decide +kernel
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2924tl c2924tr (by decide +kernel) c2924tl_closed c2924tr_closed
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 22658319207
noncomputable def c2925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccfcd03c83f20334ccd000003103c43cd
noncomputable def c2925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cfcf3f3fccc3ff0fff3f
noncomputable def c2925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2925tl c2925tr
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2925t⟩
theorem c2925tl_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tl.values = true := by
  decide +kernel
theorem c2925tr_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tr.values = true := by
  decide +kernel
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2925tl c2925tr (by decide +kernel) c2925tl_closed c2925tr_closed
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 21826335287
noncomputable def c2926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ff00330fccf203cb0f2f3c8cfd03f70fd00c40003033c0cc0c7cfd
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2926t⟩
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  decide +kernel
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 22146335287
noncomputable def c2927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f40f2c00c0310000c00303003d
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2927t⟩
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  decide +kernel
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 22786335287
noncomputable def c2928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f40f2c0cc0310000cc0303033d
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2928t⟩
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928t.values = true := by
  decide +kernel
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 21791135447
noncomputable def c2929tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf303fc00003c00fc00c3c
noncomputable def c2929tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03c7cf1ffc7c313ff3ffc00c7f31
noncomputable def c2929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2929tll c2929tlr
noncomputable def c2929trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20ff7ffd03c8cfd3cf7f3d03f7cfd
noncomputable def c2929trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3cfff3f33fcc3ff338fceff3833f
noncomputable def c2929tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2929trl c2929trr
noncomputable def c2929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2929tl c2929tr
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2929t⟩
theorem c2929tll_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tll.values = true := by
  decide +kernel
theorem c2929tlr_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tlr.values = true := by
  decide +kernel
theorem c2929tl_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2929tll c2929tlr (by decide +kernel) c2929tll_closed c2929tlr_closed
theorem c2929trl_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929trl.values = true := by
  decide +kernel
theorem c2929trr_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929trr.values = true := by
  decide +kernel
theorem c2929tr_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2929trl c2929trr (by decide +kernel) c2929trl_closed c2929trr_closed
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2929tl c2929tr (by decide +kernel) c2929tl_closed c2929tr_closed
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 21823135447
noncomputable def c2930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f7c31fff00310fc4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c2930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff3f8c3f0ffc0f20fc8ffdf3f43fdfff4cfe
noncomputable def c2930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2930tl c2930tr
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2930t⟩
theorem c2930tl_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tl.values = true := by
  decide +kernel
theorem c2930tr_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tr.values = true := by
  decide +kernel
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2930tl c2930tr (by decide +kernel) c2930tl_closed c2930tr_closed
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 22338335467
noncomputable def c2931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff0c80f2f00c0fd33f7c3c0000c3c00c7cfd
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2931t⟩
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  decide +kernel
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 22338335487
noncomputable def c2932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c400030f00fd
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2932t⟩
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932t.values = true := by
  decide +kernel
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 22978335487
noncomputable def c2933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd00c40fd33f4cfc0000c3cf0f3cfc
noncomputable def c2933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc333ff7ffd03c8c3f
noncomputable def c2933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2933tl c2933tr
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2933t⟩
theorem c2933tl_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933tl.values = true := by
  decide +kernel
theorem c2933tr_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933tr.values = true := by
  decide +kernel
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2933tl c2933tr (by decide +kernel) c2933tl_closed c2933tr_closed
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 21781543267
noncomputable def c2934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f40f2333bc31000030c00c4c3d
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2934t⟩
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  decide +kernel
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 21781543467
noncomputable def c2935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf0c4c3df0f7f3c000033c3cf0031
noncomputable def c2935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcce30ffcf2f3f40f233c8cce
noncomputable def c2935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2935tl c2935tr
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2935t⟩
theorem c2935tl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tl.values = true := by
  decide +kernel
theorem c2935tr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tr.values = true := by
  decide +kernel
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2935tl c2935tr (by decide +kernel) c2935tl_closed c2935tr_closed
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 22491943207
noncomputable def c2936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f7c31fcc7cf1f303fc00003c00fc00031
noncomputable def c2936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcc333cccc3f0c38cce03f403203c8fce
noncomputable def c2936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2936tl c2936tr
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2936t⟩
theorem c2936tl_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tl.values = true := by
  decide +kernel
theorem c2936tr_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tr.values = true := by
  decide +kernel
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2936tl c2936tr (by decide +kernel) c2936tl_closed c2936tr_closed
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 21791143207
noncomputable def c2937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdfcf7c3d3cf40fdffc40f1f3c7c310000031fcc4c3d
noncomputable def c2937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfcc3f0cfff3f3f38ccef3380f23ff7ffd0fcbfce
noncomputable def c2937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2937tl c2937tr
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2937t⟩
theorem c2937tl_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tl.values = true := by
  decide +kernel
theorem c2937tr_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tr.values = true := by
  decide +kernel
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2937tl c2937tr (by decide +kernel) c2937tl_closed c2937tr_closed
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 21823143207
noncomputable def c2938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0fc4c3d0000031f0c7c3d
noncomputable def c2938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcfff33fbcfefff40f20fc8c3f
noncomputable def c2938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2938tl c2938tr
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2938t⟩
theorem c2938tl_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tl.values = true := by
  decide +kernel
theorem c2938tr_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tr.values = true := by
  decide +kernel
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2938tl c2938tr (by decide +kernel) c2938tl_closed c2938tr_closed
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 21765551327
noncomputable def c2939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f230380ce00c4c31000300000300fd
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2939t⟩
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939t.values = true := by
  decide +kernel
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 21765551527
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3100f033c00c40c00003000cc030c0
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0ce30fcc0e3cc40fd03c8f0e
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 21839151207
noncomputable def c2941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ff00330fcc0e33cbcf2f0380f233f7cfd03f400000c7031c3f70f2
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2941t⟩
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  decide +kernel
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 22799151207
noncomputable def c2942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3cf7f3d03f40310000cc0f30033d
noncomputable def c2942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03330fcc0e03c8cf2f3cbc0e
noncomputable def c2942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2942tl c2942tr
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2942t⟩
theorem c2942tl_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tl.values = true := by
  decide +kernel
theorem c2942tr_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tr.values = true := by
  decide +kernel
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2942tl c2942tr (by decide +kernel) c2942tl_closed c2942tr_closed
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 21848751207
noncomputable def c2943tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f4003d0c0f4f03100003c000000c7f031
noncomputable def c2943tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f430fd3c3f7f33d00cf4333d3ccf400fd
noncomputable def c2943tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c2943tll c2943tlr
noncomputable def c2943trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03bf0f20c03830f23c0cbf032003c8f0f2
noncomputable def c2943trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fc303f3c0fcf0030c338f0cefc33bf003
noncomputable def c2943tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c2943trl c2943trr
noncomputable def c2943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2943tl c2943tr
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2943t⟩
theorem c2943tll_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tll.values = true := by
  decide +kernel
theorem c2943tlr_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tlr.values = true := by
  decide +kernel
theorem c2943tl_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c2943tll c2943tlr (by decide +kernel) c2943tll_closed c2943tlr_closed
theorem c2943trl_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943trl.values = true := by
  decide +kernel
theorem c2943trr_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943trr.values = true := by
  decide +kernel
theorem c2943tr_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c2943trl c2943trr (by decide +kernel) c2943trl_closed c2943trr_closed
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2943tl c2943tr (by decide +kernel) c2943tl_closed c2943tr_closed
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 22373551207
noncomputable def c2944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f30fbc3203cbc3e33f7c3d03f40310003c0030f7cfd
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2944t⟩
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  decide +kernel
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 21826399427
noncomputable def c2945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d00c4ffcfff03f1f3f00fc33f0c3c0003c00f0f03fc
noncomputable def c2945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3f20f0fffd0ff4ffd03c8c3f
noncomputable def c2945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2945tl c2945tr
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2945t⟩
theorem c2945tl_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tl.values = true := by
  decide +kernel
theorem c2945tr_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tr.values = true := by
  decide +kernel
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2945tl c2945tr (by decide +kernel) c2945tl_closed c2945tr_closed
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 21826399447
noncomputable def c2946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30f40fd33f403100000fc0ff03f1
noncomputable def c2946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f03c83f20f0c0ff
noncomputable def c2946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2946tl c2946tr
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2946t⟩
theorem c2946tl_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tl.values = true := by
  decide +kernel
theorem c2946tr_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tr.values = true := by
  decide +kernel
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2946tl c2946tr (by decide +kernel) c2946tl_closed c2946tr_closed
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 21826399487
noncomputable def c2947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03c83c300c400003f00fd
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2947t⟩
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  decide +kernel
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 22466399227
noncomputable def c2948tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2693be753351a000ad4cd6a8002b53354d00005280000000040134d00005088d3400014a009a0002d4c
noncomputable def c2948tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d34a9df5929a8df33a5ca6b57cce9729ad0153a5cd6a93be75300048053a5ca6a2054e970004df33a5c
noncomputable def c2948tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3649194401100) c2948tlll c2948tllr
noncomputable def c2948tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17ccee740004ef92810000014ee7754d6677d64d534a9df59134d6677d648d3599df5900000002281
noncomputable def c2948tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd6a80029ba409a000a6e9d4680029ba69a8df33bbda6a2054eef69ad0153bbd00137cceef69ad5f33bbd
noncomputable def c2948tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1209351101) c2948tlrl c2948tlrr
noncomputable def c2948tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2425895746916) c2948tll c2948tlr
noncomputable def c2948trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x137cb5f4a9a8814d7d2a6b40535f480005f25382d4693be5ba75aa4ef96e900000114e08004814d7d2
noncomputable def c2948trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25e002a6dc0002a77ca7000199df29c0038002997a6b57cb5f480000a77483000199dd20c003cef9997
noncomputable def c2948trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2862829721554) c2948trll c2948trlr
noncomputable def c2948trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd53599de3ad34d66778eb8d3599de3ae34d2a778ebd53599df31d34d2a778ebd534a9de3ad34d6677cc78d34a9df31f54d2a77cc7d69f3be66df5a7800a9b7025f3be66df517cef99b74d34a9df31e34d6677cc7
noncomputable def c2948tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3648440543671) c2948trl c2948trr
noncomputable def c2948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41421870825) c2948tl c2948tr
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4ef9cceea9def99815300a600280010000), (unpackWindows 10 3 5 0x29ad6a9a8d349a6b5aa6a3402694d440048000), c2948t⟩
theorem c2948tlll_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948tlll.values = true := by
  decide +kernel
theorem c2948tllr_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948tllr.values = true := by
  decide +kernel
theorem c2948tll_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3649194401100) c2948tlll c2948tllr (by decide +kernel) c2948tlll_closed c2948tllr_closed
theorem c2948tlrl_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948tlrl.values = true := by
  decide +kernel
theorem c2948tlrr_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948tlrr.values = true := by
  decide +kernel
theorem c2948tlr_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1209351101) c2948tlrl c2948tlrr (by decide +kernel) c2948tlrl_closed c2948tlrr_closed
theorem c2948tl_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2425895746916) c2948tll c2948tlr (by decide +kernel) c2948tll_closed c2948tlr_closed
theorem c2948trll_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948trll.values = true := by
  decide +kernel
theorem c2948trlr_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948trlr.values = true := by
  decide +kernel
theorem c2948trl_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2862829721554) c2948trll c2948trlr (by decide +kernel) c2948trll_closed c2948trlr_closed
theorem c2948trr_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948trr.values = true := by
  decide +kernel
theorem c2948tr_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3648440543671) c2948trl c2948trr (by decide +kernel) c2948trl_closed c2948trr_closed
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41421870825) c2948tl c2948tr (by decide +kernel) c2948tl_closed c2948tr_closed
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 22466399247
noncomputable def c2949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff70fdc0f40fd33f7031ff30031f330000f030ccc3f303f1
noncomputable def c2949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffc3fffccc3f33fc3f333cfcf3f3cbffd03c8cf20fc8ff3
noncomputable def c2949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2949tl c2949tr
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2949t⟩
theorem c2949tl_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tl.values = true := by
  decide +kernel
theorem c2949tr_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tr.values = true := by
  decide +kernel
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2949tl c2949tr (by decide +kernel) c2949tl_closed c2949tr_closed
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 22466399427
noncomputable def c2950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fd00c43f130f7cfc3ff3c3c0003c0033f3ffc
noncomputable def c2950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fc0f23ff7ffd0fc80ff
noncomputable def c2950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2950tl c2950tr
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2950t⟩
theorem c2950tl_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tl.values = true := by
  decide +kernel
theorem c2950tr_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tr.values = true := by
  decide +kernel
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2950tl c2950tr (by decide +kernel) c2950tl_closed c2950tr_closed
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 22466399447
noncomputable def c2951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcfffd03c8c3ff3f7c3d03f4ffc0000cfc00c43fd
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2951t⟩
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  decide +kernel
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 22466399487
noncomputable def c2952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03f4cfd0ff40310000cfc3ff03f1
noncomputable def c2952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0fc83f330fccff
noncomputable def c2952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2952tl c2952tr
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2952t⟩
theorem c2952tl_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952tl.values = true := by
  decide +kernel
theorem c2952tr_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952tr.values = true := by
  decide +kernel
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2952tl c2952tr (by decide +kernel) c2952tl_closed c2952tr_closed
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 23755983207
noncomputable def c2953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3ce00380ce30cc0f203f40320fc4000f00003130f43f2
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2953t⟩
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953t.values = true := by
  decide +kernel
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 23755999207
noncomputable def c2954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fccff30cc0ce0f38c3f0fc803203c80310003c0030f400e
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2954t⟩
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954t.values = true := by
  decide +kernel
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 23131847247
noncomputable def c2955tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c833323cccbf332000c7003100000c00cf00300332
noncomputable def c2955tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303f3c30ff0c30c0ffc0cef03c800ce3033830c3
noncomputable def c2955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2955tl c2955tr
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c2955t⟩
theorem c2955tl_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955tl.values = true := by
  decide +kernel
theorem c2955tr_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955tr.values = true := by
  decide +kernel
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2955tl c2955tr (by decide +kernel) c2955tl_closed c2955tr_closed
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 23131847447
noncomputable def c2956tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc803320ccc8003100000c03cf00f33031
noncomputable def c2956tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcf0c3fc30fc0ce003c800ce3033830c3
noncomputable def c2956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c2956tl c2956tr
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c2956t⟩
theorem c2956tl_closed : every (GhostNGram.checkLocal c2956M c2956S 2) c2956tl.values = true := by
  decide +kernel
theorem c2956tr_closed : every (GhostNGram.checkLocal c2956M c2956S 2) c2956tr.values = true := by
  decide +kernel
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 2) c2956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c2956tl c2956tr (by decide +kernel) c2956tl_closed c2956tr_closed
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
noncomputable def c2957M : Machine 4 := unpackMachine4 23195855207
noncomputable def c2957tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc83ff2003c80c3200cc830f233fc4c0f130fc40031000030000300c4c00d
noncomputable def c2957tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ff3fffcf03f0c30c303f3c3fc3fce0cc0c30ce03c3800ce0cf383f03
noncomputable def c2957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c2957tl c2957tr
noncomputable def c2957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c2957t⟩
theorem c2957tl_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tl.values = true := by
  decide +kernel
theorem c2957tr_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tr.values = true := by
  decide +kernel
theorem c2957t_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c2957tl c2957tr (by decide +kernel) c2957tl_closed c2957tr_closed
noncomputable def c2957 : VerifiedNonhalting4 := ⟨c2957M,
  GhostNGram.check_neverHalts c2957M c2957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2957t_closed)⟩
noncomputable def c2958M : Machine 4 := unpackMachine4 23195895207
noncomputable def c2958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f20338cc3003700d0000c0000c4332
noncomputable def c2958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2958t⟩
theorem c2958t_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958t.values = true := by
  decide +kernel
noncomputable def c2958 : VerifiedNonhalting4 := ⟨c2958M,
  GhostNGram.check_neverHalts c2958M c2958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2958t_closed)⟩
noncomputable def c2959M : Machine 4 := unpackMachine4 23195935207
noncomputable def c2959t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f003c800ce0c30cc03d000033000000c40332
noncomputable def c2959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2959t⟩
theorem c2959t_closed : every (GhostNGram.checkLocal c2959M c2959S 2) c2959t.values = true := by
  decide +kernel
noncomputable def c2959 : VerifiedNonhalting4 := ⟨c2959M,
  GhostNGram.check_neverHalts c2959M c2959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2959t_closed)⟩
noncomputable def c2960M : Machine 4 := unpackMachine4 23195975207
noncomputable def c2960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f033833203c8cc30cf4331c0f4cc000000c000c733d
noncomputable def c2960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2960t⟩
theorem c2960t_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960t.values = true := by
  decide +kernel
noncomputable def c2960 : VerifiedNonhalting4 := ⟨c2960M,
  GhostNGram.check_neverHalts c2960M c2960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2960t_closed)⟩
noncomputable def c2961M : Machine 4 := unpackMachine4 23771847327
noncomputable def c2961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f20338cf3f030031000000c3030332
noncomputable def c2961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2961t⟩
theorem c2961t_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961t.values = true := by
  decide +kernel
noncomputable def c2961 : VerifiedNonhalting4 := ⟨c2961M,
  GhostNGram.check_neverHalts c2961M c2961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2961t_closed)⟩
noncomputable def c2962M : Machine 4 := unpackMachine4 23771847387
noncomputable def c2962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0ce33cc3320003c0c00c40f2
noncomputable def c2962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2962t⟩
theorem c2962t_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962t.values = true := by
  decide +kernel
noncomputable def c2962 : VerifiedNonhalting4 := ⟨c2962M,
  GhostNGram.check_neverHalts c2962M c2962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2962t_closed)⟩
noncomputable def c2963M : Machine 4 := unpackMachine4 23771847527
noncomputable def c2963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3f3c00003c0f0f0cfc
noncomputable def c2963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcff330fc0ce0cc433203c8cf3
noncomputable def c2963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2963tl c2963tr
noncomputable def c2963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2963t⟩
theorem c2963tl_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963tl.values = true := by
  decide +kernel
theorem c2963tr_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963tr.values = true := by
  decide +kernel
theorem c2963t_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2963tl c2963tr (by decide +kernel) c2963tl_closed c2963tr_closed
noncomputable def c2963 : VerifiedNonhalting4 := ⟨c2963M,
  GhostNGram.check_neverHalts c2963M c2963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2963t_closed)⟩
noncomputable def c2964M : Machine 4 := unpackMachine4 23771847587
noncomputable def c2964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3fcc3ce33ccc3f03c80310ccbcfc0003c3cfff00ce
noncomputable def c2964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2964t⟩
theorem c2964t_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964t.values = true := by
  decide +kernel
noncomputable def c2964 : VerifiedNonhalting4 := ⟨c2964M,
  GhostNGram.check_neverHalts c2964M c2964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2964t_closed)⟩
noncomputable def c2965M : Machine 4 := unpackMachine4 23835855207
noncomputable def c2965tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc8fff13c0340c323c0c4f0f100003c000000c4f3f1
noncomputable def c2965tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc33330fccc30f30c33833ce00c380f0e003383fce
noncomputable def c2965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2965tl c2965tr
noncomputable def c2965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c2965t⟩
theorem c2965tl_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965tl.values = true := by
  decide +kernel
theorem c2965tr_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965tr.values = true := by
  decide +kernel
theorem c2965t_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2965tl c2965tr (by decide +kernel) c2965tl_closed c2965tr_closed
noncomputable def c2965 : VerifiedNonhalting4 := ⟨c2965M,
  GhostNGram.check_neverHalts c2965M c2965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2965t_closed)⟩
noncomputable def c2966M : Machine 4 := unpackMachine4 23835935207
noncomputable def c2966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f20338cf330f7c3d0003c0000c4332
noncomputable def c2966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2966t⟩
theorem c2966t_closed : every (GhostNGram.checkLocal c2966M c2966S 1) c2966t.values = true := by
  decide +kernel
noncomputable def c2966 : VerifiedNonhalting4 := ⟨c2966M,
  GhostNGram.check_neverHalts c2966M c2966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2966t_closed)⟩
noncomputable def c2967M : Machine 4 := unpackMachine4 23775071207
noncomputable def c2967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0ce0ccc30d0000cc000c40f2
noncomputable def c2967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2967t⟩
theorem c2967t_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967t.values = true := by
  decide +kernel
noncomputable def c2967 : VerifiedNonhalting4 := ⟨c2967M,
  GhostNGram.check_neverHalts c2967M c2967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2967t_closed)⟩
noncomputable def c2968M : Machine 4 := unpackMachine4 23775111207
noncomputable def c2968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d0c37cc000c400d3c03f000000c00f000cc0
noncomputable def c2968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc3333cccc3f033803300c80f20038c33
noncomputable def c2968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2968tl c2968tr
noncomputable def c2968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2968t⟩
theorem c2968tl_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968tl.values = true := by
  decide +kernel
theorem c2968tr_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968tr.values = true := by
  decide +kernel
theorem c2968t_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2968tl c2968tr (by decide +kernel) c2968tl_closed c2968tr_closed
noncomputable def c2968 : VerifiedNonhalting4 := ⟨c2968M,
  GhostNGram.check_neverHalts c2968M c2968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2968t_closed)⟩
noncomputable def c2969M : Machine 4 := unpackMachine4 23775151207
noncomputable def c2969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fc33330fc33f03380f233c80310000cc00cf4cce
noncomputable def c2969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2969t⟩
theorem c2969t_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969t.values = true := by
  decide +kernel
noncomputable def c2969 : VerifiedNonhalting4 := ⟨c2969M,
  GhostNGram.check_neverHalts c2969M c2969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2969t_closed)⟩
noncomputable def c2970M : Machine 4 := unpackMachine4 23077519427
noncomputable def c2970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c80fe00fc0310003c0030f0c0d
noncomputable def c2970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2970t⟩
theorem c2970t_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970t.values = true := by
  decide +kernel
noncomputable def c2970 : VerifiedNonhalting4 := ⟨c2970M,
  GhostNGram.check_neverHalts c2970M c2970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2970t_closed)⟩
noncomputable def c2971M : Machine 4 := unpackMachine4 23077599427
noncomputable def c2971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f003130f7c3c0003c0030f0cfc
noncomputable def c2971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30fc0ff33fcffe0fc80fe0ffbffe
noncomputable def c2971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2971tl c2971tr
noncomputable def c2971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2971t⟩
theorem c2971tl_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971tl.values = true := by
  decide +kernel
theorem c2971tr_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971tr.values = true := by
  decide +kernel
theorem c2971t_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2971tl c2971tr (by decide +kernel) c2971tl_closed c2971tr_closed
noncomputable def c2971 : VerifiedNonhalting4 := ⟨c2971M,
  GhostNGram.check_neverHalts c2971M c2971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2971t_closed)⟩
noncomputable def c2972M : Machine 4 := unpackMachine4 23467847327
noncomputable def c2972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330fc0f230f80fef030031000000c3033c32
noncomputable def c2972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2972t⟩
theorem c2972t_closed : every (GhostNGram.checkLocal c2972M c2972S 1) c2972t.values = true := by
  decide +kernel
noncomputable def c2972 : VerifiedNonhalting4 := ⟨c2972M,
  GhostNGram.check_neverHalts c2972M c2972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2972t_closed)⟩
noncomputable def c2973M : Machine 4 := unpackMachine4 23467847387
noncomputable def c2973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3ff3f80fe33fbc0330fbc3203cbc0c0000c0c00c7c3e
noncomputable def c2973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2973t⟩
theorem c2973t_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973t.values = true := by
  decide +kernel
noncomputable def c2973 : VerifiedNonhalting4 := ⟨c2973M,
  GhostNGram.check_neverHalts c2973M c2973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2973t_closed)⟩
noncomputable def c2974M : Machine 4 := unpackMachine4 23467847527
noncomputable def c2974tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f3c3c00003c030f0f3c
noncomputable def c2974tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2fcc80f2f3c83313ff3ffc00c7c32
noncomputable def c2974tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2974tll c2974tlr
noncomputable def c2974trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f3f8ffefff80fef0f8f3efcf8cfe
noncomputable def c2974trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3ff30ffc330fcf3f
noncomputable def c2974tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c2974trl c2974trr
noncomputable def c2974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2974tl c2974tr
noncomputable def c2974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2974t⟩
theorem c2974tll_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974tll.values = true := by
  decide +kernel
theorem c2974tlr_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974tlr.values = true := by
  decide +kernel
theorem c2974tl_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2974tll c2974tlr (by decide +kernel) c2974tll_closed c2974tlr_closed
theorem c2974trl_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974trl.values = true := by
  decide +kernel
theorem c2974trr_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974trr.values = true := by
  decide +kernel
theorem c2974tr_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c2974trl c2974trr (by decide +kernel) c2974trl_closed c2974trr_closed
theorem c2974t_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2974tl c2974tr (by decide +kernel) c2974tl_closed c2974tr_closed
noncomputable def c2974 : VerifiedNonhalting4 := ⟨c2974M,
  GhostNGram.check_neverHalts c2974M c2974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2974t_closed)⟩
noncomputable def c2975M : Machine 4 := unpackMachine4 23467847587
noncomputable def c2975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f83f230fbc3e00c7c320000c3cf0f00f2
noncomputable def c2975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30fc0ff33ffffef3f83fe3ffbc03
noncomputable def c2975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2975tl c2975tr
noncomputable def c2975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2975t⟩
theorem c2975tl_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975tl.values = true := by
  decide +kernel
theorem c2975tr_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975tr.values = true := by
  decide +kernel
theorem c2975t_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2975tl c2975tr (by decide +kernel) c2975tl_closed c2975tr_closed
noncomputable def c2975 : VerifiedNonhalting4 := ⟨c2975M,
  GhostNGram.check_neverHalts c2975M c2975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2975t_closed)⟩
noncomputable def c2976M : Machine 4 := unpackMachine4 23787983207
noncomputable def c2976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffdf0c83fd33f7cfd3ff4c3df0f40310003c000fc40fd
noncomputable def c2976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffc333ffbffe30fccfef3fbc3e0fc8c3e03f83fe
noncomputable def c2976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2976tl c2976tr
noncomputable def c2976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2976t⟩
theorem c2976tl_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tl.values = true := by
  decide +kernel
theorem c2976tr_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tr.values = true := by
  decide +kernel
theorem c2976t_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2976tl c2976tr (by decide +kernel) c2976tl_closed c2976tr_closed
noncomputable def c2976 : VerifiedNonhalting4 := ⟨c2976M,
  GhostNGram.check_neverHalts c2976M c2976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2976t_closed)⟩
noncomputable def c2977M : Machine 4 := unpackMachine4 23787999207
noncomputable def c2977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f80f20fc8c3e30f7c3d0003c0000c7c32
noncomputable def c2977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3f03fccff3ffbffe33fbcfe0ffbc33
noncomputable def c2977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2977tl c2977tr
noncomputable def c2977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2977t⟩
theorem c2977tl_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977tl.values = true := by
  decide +kernel
theorem c2977tr_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977tr.values = true := by
  decide +kernel
theorem c2977t_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2977tl c2977tr (by decide +kernel) c2977tl_closed c2977tr_closed
noncomputable def c2977 : VerifiedNonhalting4 := ⟨c2977M,
  GhostNGram.check_neverHalts c2977M c2977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2977t_closed)⟩
noncomputable def c2978M : Machine 4 := unpackMachine4 24107847327
noncomputable def c2978tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3c33f0c3333c0c000000c303030c
noncomputable def c2978tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcf2ffcbf32ff30031f0c80f2
noncomputable def c2978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2978tll c2978tlr
noncomputable def c2978trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefff8cfe3cfbf3e03fbcfe
noncomputable def c2978trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3ff3cfff330fcf3f
noncomputable def c2978tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2978trl c2978trr
noncomputable def c2978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2978tl c2978tr
noncomputable def c2978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2978t⟩
theorem c2978tll_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978tll.values = true := by
  decide +kernel
theorem c2978tlr_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978tlr.values = true := by
  decide +kernel
theorem c2978tl_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2978tll c2978tlr (by decide +kernel) c2978tll_closed c2978tlr_closed
theorem c2978trl_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978trl.values = true := by
  decide +kernel
theorem c2978trr_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978trr.values = true := by
  decide +kernel
theorem c2978tr_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2978trl c2978trr (by decide +kernel) c2978trl_closed c2978trr_closed
theorem c2978t_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2978tl c2978tr (by decide +kernel) c2978tl_closed c2978tr_closed
noncomputable def c2978 : VerifiedNonhalting4 := ⟨c2978M,
  GhostNGram.check_neverHalts c2978M c2978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2978t_closed)⟩
noncomputable def c2979M : Machine 4 := unpackMachine4 24107847387
noncomputable def c2979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ef0f8f3effc80f2f3c8c3ef0cbfcc00c7ccc0000ccc3f33f32
noncomputable def c2979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cfcc3ff0fcf3ff3cfc33fcccffe33fbcfefffbff3
noncomputable def c2979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2979tl c2979tr
noncomputable def c2979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2979t⟩
theorem c2979tl_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979tl.values = true := by
  decide +kernel
theorem c2979tr_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979tr.values = true := by
  decide +kernel
theorem c2979t_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2979tl c2979tr (by decide +kernel) c2979tl_closed c2979tr_closed
noncomputable def c2979 : VerifiedNonhalting4 := ⟨c2979M,
  GhostNGram.check_neverHalts c2979M c2979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2979t_closed)⟩
noncomputable def c2980M : Machine 4 := unpackMachine4 24107847527
noncomputable def c2980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fbff230f80f2f0cbf32f3c80313ff3ffcf3f00000f00cfc0ff0331
noncomputable def c2980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3fffccc3f3cfff33fffbc33f3fbf3e03f8cfe3ffbcf3
noncomputable def c2980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2980tl c2980tr
noncomputable def c2980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2980t⟩
theorem c2980tl_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tl.values = true := by
  decide +kernel
theorem c2980tr_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tr.values = true := by
  decide +kernel
theorem c2980t_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2980tl c2980tr (by decide +kernel) c2980tl_closed c2980tr_closed
noncomputable def c2980 : VerifiedNonhalting4 := ⟨c2980M,
  GhostNGram.check_neverHalts c2980M c2980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2980t_closed)⟩
noncomputable def c2981M : Machine 4 := unpackMachine4 24107847587
noncomputable def c2981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f83f230fbc3e00c7c320000cfcf3f00f2
noncomputable def c2981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcffffffbc33f3f83fe3ff8c3f
noncomputable def c2981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2981tl c2981tr
noncomputable def c2981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2981t⟩
theorem c2981tl_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981tl.values = true := by
  decide +kernel
theorem c2981tr_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981tr.values = true := by
  decide +kernel
theorem c2981t_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2981tl c2981tr (by decide +kernel) c2981tl_closed c2981tr_closed
noncomputable def c2981 : VerifiedNonhalting4 := ⟨c2981M,
  GhostNGram.check_neverHalts c2981M c2981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2981t_closed)⟩
noncomputable def c2982M : Machine 4 := unpackMachine4 23807047287
noncomputable def c2982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0ff83f23fc80fe00c40f20000ccc3f30cf2
noncomputable def c2982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3fff0ff0ff0fcf03f30fccff
noncomputable def c2982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2982tl c2982tr
noncomputable def c2982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2982t⟩
theorem c2982tl_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tl.values = true := by
  decide +kernel
theorem c2982tr_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tr.values = true := by
  decide +kernel
theorem c2982t_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2982tl c2982tr (by decide +kernel) c2982tl_closed c2982tr_closed
noncomputable def c2982 : VerifiedNonhalting4 := ⟨c2982M,
  GhostNGram.check_neverHalts c2982M c2982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2982t_closed)⟩
noncomputable def c2983M : Machine 4 := unpackMachine4 23807047467
noncomputable def c2983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc3fefff8c3f03f80f2f0f8ffc0000cfc00c7cfe
noncomputable def c2983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2983t⟩
theorem c2983t_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983t.values = true := by
  decide +kernel
noncomputable def c2983 : VerifiedNonhalting4 := ⟨c2983M,
  GhostNGram.check_neverHalts c2983M c2983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2983t_closed)⟩
noncomputable def c2984M : Machine 4 := unpackMachine4 23807047487
noncomputable def c2984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe0fc80fe33f80310000cfc3ff00f2
noncomputable def c2984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fccc3ff0ffcff
noncomputable def c2984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2984tl c2984tr
noncomputable def c2984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2984t⟩
theorem c2984tl_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tl.values = true := by
  decide +kernel
theorem c2984tr_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tr.values = true := by
  decide +kernel
theorem c2984t_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2984tl c2984tr (by decide +kernel) c2984tl_closed c2984tr_closed
noncomputable def c2984 : VerifiedNonhalting4 := ⟨c2984M,
  GhostNGram.check_neverHalts c2984M c2984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2984t_closed)⟩
noncomputable def c2985M : Machine 4 := unpackMachine4 24392647267
noncomputable def c2985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0f200000cc00c400e
noncomputable def c2985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2985t⟩
theorem c2985t_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985t.values = true := by
  decide +kernel
noncomputable def c2985 : VerifiedNonhalting4 := ⟨c2985M,
  GhostNGram.check_neverHalts c2985M c2985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2985t_closed)⟩
noncomputable def c2986M : Machine 4 := unpackMachine4 24405447267
noncomputable def c2986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0f200000cc00c400e
noncomputable def c2986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2986t⟩
theorem c2986t_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986t.values = true := by
  decide +kernel
noncomputable def c2986 : VerifiedNonhalting4 := ⟨c2986M,
  GhostNGram.check_neverHalts c2986M c2986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2986t_closed)⟩
noncomputable def c2987M : Machine 4 := unpackMachine4 24408647267
noncomputable def c2987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0f200000cc00c400e
noncomputable def c2987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2987t⟩
theorem c2987t_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987t.values = true := by
  decide +kernel
noncomputable def c2987 : VerifiedNonhalting4 := ⟨c2987M,
  GhostNGram.check_neverHalts c2987M c2987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2987t_closed)⟩
noncomputable def c2988M : Machine 4 := unpackMachine4 24437447267
noncomputable def c2988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff0cf83c330fc33103c80cc00000c000c403e
noncomputable def c2988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2988t⟩
theorem c2988t_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988t.values = true := by
  decide +kernel
noncomputable def c2988 : VerifiedNonhalting4 := ⟨c2988M,
  GhostNGram.check_neverHalts c2988M c2988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2988t_closed)⟩
noncomputable def c2989M : Machine 4 := unpackMachine4 24440647267
noncomputable def c2989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83f103c803100000cc0f300f1
noncomputable def c2989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f03f83fe0f0c0ff
noncomputable def c2989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2989tl c2989tr
noncomputable def c2989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2989t⟩
theorem c2989tl_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tl.values = true := by
  decide +kernel
theorem c2989tr_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tr.values = true := by
  decide +kernel
theorem c2989t_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2989tl c2989tr (by decide +kernel) c2989tl_closed c2989tr_closed
noncomputable def c2989 : VerifiedNonhalting4 := ⟨c2989M,
  GhostNGram.check_neverHalts c2989M c2989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2989t_closed)⟩
noncomputable def c2990M : Machine 4 := unpackMachine4 24405447367
noncomputable def c2990tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0c003300c303330000030000c030c0
noncomputable def c2990tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3130c7c313cc40cccc30f0cfc30031
noncomputable def c2990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2990tll c2990tlr
noncomputable def c2990trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce303bc0e03380f230cbc320cc800e
noncomputable def c2990trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0cc3f3cfff03300fc033c0ccc3
noncomputable def c2990tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2990trl c2990trr
noncomputable def c2990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2990tl c2990tr
noncomputable def c2990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2990t⟩
theorem c2990tll_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tll.values = true := by
  decide +kernel
theorem c2990tlr_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tlr.values = true := by
  decide +kernel
theorem c2990tl_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2990tll c2990tlr (by decide +kernel) c2990tll_closed c2990tlr_closed
theorem c2990trl_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990trl.values = true := by
  decide +kernel
theorem c2990trr_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990trr.values = true := by
  decide +kernel
theorem c2990tr_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2990trl c2990trr (by decide +kernel) c2990trl_closed c2990trr_closed
theorem c2990t_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2990tl c2990tr (by decide +kernel) c2990tl_closed c2990tr_closed
noncomputable def c2990 : VerifiedNonhalting4 := ⟨c2990M,
  GhostNGram.check_neverHalts c2990M c2990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2990t_closed)⟩
noncomputable def c2991M : Machine 4 := unpackMachine4 24437447367
noncomputable def c2991tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333c0c03330c03030c00003000cc003c0
noncomputable def c2991tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4c31f0c43313f33fccf3303cccf30031
noncomputable def c2991tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2991tll c2991tlr
noncomputable def c2991trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33f833e3cfbf3e3ccbf3230cbc320cc80f2
noncomputable def c2991trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc330fcf3ff30c3c3f00ff03330cfc3
noncomputable def c2991tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2991trl c2991trr
noncomputable def c2991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2991tl c2991tr
noncomputable def c2991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2991t⟩
theorem c2991tll_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991tll.values = true := by
  decide +kernel
theorem c2991tlr_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991tlr.values = true := by
  decide +kernel
theorem c2991tl_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2991tll c2991tlr (by decide +kernel) c2991tll_closed c2991tlr_closed
theorem c2991trl_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991trl.values = true := by
  decide +kernel
theorem c2991trr_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991trr.values = true := by
  decide +kernel
theorem c2991tr_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2991trl c2991trr (by decide +kernel) c2991trl_closed c2991trr_closed
theorem c2991t_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2991tl c2991tr (by decide +kernel) c2991tl_closed c2991tr_closed
noncomputable def c2991 : VerifiedNonhalting4 := ⟨c2991M,
  GhostNGram.check_neverHalts c2991M c2991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2991t_closed)⟩
noncomputable def c2992M : Machine 4 := unpackMachine4 24386279427
noncomputable def c2992tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f30fc33f3c3c0003c0030f00fc
noncomputable def c2992tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8c0df034031cff0ffcfff3031
noncomputable def c2992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2992tll c2992tlr
noncomputable def c2992trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcfc3ff0c3c333cbcf2c00f3c3
noncomputable def c2992trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c2992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c2992trl c2992trr
noncomputable def c2992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2992tl c2992tr
noncomputable def c2992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2992t⟩
theorem c2992tll_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992tll.values = true := by
  decide +kernel
theorem c2992tlr_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992tlr.values = true := by
  decide +kernel
theorem c2992tl_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2992tll c2992tlr (by decide +kernel) c2992tll_closed c2992tlr_closed
theorem c2992trl_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992trl.values = true := by
  decide +kernel
theorem c2992trr_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992trr.values = true := by
  decide +kernel
theorem c2992tr_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c2992trl c2992trr (by decide +kernel) c2992trl_closed c2992trr_closed
theorem c2992t_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2992tl c2992tr (by decide +kernel) c2992tl_closed c2992tr_closed
noncomputable def c2992 : VerifiedNonhalting4 := ⟨c2992M,
  GhostNGram.check_neverHalts c2992M c2992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2992t_closed)⟩
noncomputable def c2993M : Machine 4 := unpackMachine4 24386295427
noncomputable def c2993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc0f20034c0d0f0cc3c03f3c000000c0000f0031
noncomputable def c2993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2993t⟩
theorem c2993t_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993t.values = true := by
  decide +kernel
noncomputable def c2993 : VerifiedNonhalting4 := ⟨c2993M,
  GhostNGram.check_neverHalts c2993M c2993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2993t_closed)⟩
noncomputable def c2994M : Machine 4 := unpackMachine4 24386303427
noncomputable def c2994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fcc0d03c83c303f00310003c0030f000d
noncomputable def c2994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2994t⟩
theorem c2994t_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994t.values = true := by
  decide +kernel
noncomputable def c2994 : VerifiedNonhalting4 := ⟨c2994M,
  GhostNGram.check_neverHalts c2994M c2994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2994t_closed)⟩
noncomputable def c2995M : Machine 4 := unpackMachine4 24386319427
noncomputable def c2995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc03f30fc0c303c80030f0c00d03f003100f00003003c0030f0c0d
noncomputable def c2995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2995t⟩
theorem c2995t_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995t.values = true := by
  decide +kernel
noncomputable def c2995 : VerifiedNonhalting4 := ⟨c2995M,
  GhostNGram.check_neverHalts c2995M c2995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2995t_closed)⟩
noncomputable def c2996M : Machine 4 := unpackMachine4 24386375427
noncomputable def c2996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f20f0cc3f03f00310003c0030f0c3d
noncomputable def c2996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2996t⟩
theorem c2996t_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996t.values = true := by
  decide +kernel
noncomputable def c2996 : VerifiedNonhalting4 := ⟨c2996M,
  GhostNGram.check_neverHalts c2996M c2996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2996t_closed)⟩
noncomputable def c2997M : Machine 4 := unpackMachine4 24386383427
noncomputable def c2997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d00c4ffcfff03f1f3f00fc33f0c3c0003c00f0f03fc
noncomputable def c2997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0f0cc3f33ffffd03c83fd33f7cfd3ff43f2
noncomputable def c2997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2997tl c2997tr
noncomputable def c2997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2997t⟩
theorem c2997tl_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tl.values = true := by
  decide +kernel
theorem c2997tr_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tr.values = true := by
  decide +kernel
theorem c2997t_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2997tl c2997tr (by decide +kernel) c2997tl_closed c2997tr_closed
noncomputable def c2997 : VerifiedNonhalting4 := ⟨c2997M,
  GhostNGram.check_neverHalts c2997M c2997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2997t_closed)⟩
noncomputable def c2998M : Machine 4 := unpackMachine4 24386263447
noncomputable def c2998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33343cd033700d30370cdc0c73fc00c70fc00000fc0ff000d
noncomputable def c2998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffc3ffc3f03fccff3f0c3c3cf0f0f23f340f233c8c3f
noncomputable def c2998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2998tl c2998tr
noncomputable def c2998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2998t⟩
theorem c2998tl_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998tl.values = true := by
  decide +kernel
theorem c2998tr_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998tr.values = true := by
  decide +kernel
theorem c2998t_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2998tl c2998tr (by decide +kernel) c2998tl_closed c2998tr_closed
noncomputable def c2998 : VerifiedNonhalting4 := ⟨c2998M,
  GhostNGram.check_neverHalts c2998M c2998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2998t_closed)⟩
noncomputable def c2999M : Machine 4 := unpackMachine4 24386303447
noncomputable def c2999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c83c330fc00d00000fc00c4c0d
noncomputable def c2999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2999t⟩
theorem c2999t_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999t.values = true := by
  decide +kernel
noncomputable def c2999 : VerifiedNonhalting4 := ⟨c2999M,
  GhostNGram.check_neverHalts c2999M c2999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2999t_closed)⟩
noncomputable def c3000M : Machine 4 := unpackMachine4 24386335447
noncomputable def c3000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c83c330fc0310003c0003f0c3d
noncomputable def c3000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3000t⟩
theorem c3000t_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000t.values = true := by
  decide +kernel
noncomputable def c3000 : VerifiedNonhalting4 := ⟨c3000M,
  GhostNGram.check_neverHalts c3000M c3000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3000t_closed)⟩
noncomputable def c3001M : Machine 4 := unpackMachine4 24386375447
noncomputable def c3001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fcc3d00000fc00c40f2
noncomputable def c3001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3001t⟩
theorem c3001t_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001t.values = true := by
  decide +kernel
noncomputable def c3001 : VerifiedNonhalting4 := ⟨c3001M,
  GhostNGram.check_neverHalts c3001M c3001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3001t_closed)⟩
noncomputable def c3002M : Machine 4 := unpackMachine4 24386383447
noncomputable def c3002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30f40fd33f403100000fc0ff03f1
noncomputable def c3002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f03c83f20f0c0ff
noncomputable def c3002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3002tl c3002tr
noncomputable def c3002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3002t⟩
theorem c3002tl_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002tl.values = true := by
  decide +kernel
theorem c3002tr_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002tr.values = true := by
  decide +kernel
theorem c3002t_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3002tl c3002tr (by decide +kernel) c3002tl_closed c3002tr_closed
noncomputable def c3002 : VerifiedNonhalting4 := ⟨c3002M,
  GhostNGram.check_neverHalts c3002M c3002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3002t_closed)⟩
noncomputable def c3003M : Machine 4 := unpackMachine4 24386399447
noncomputable def c3003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fcc3d00000fc00c40f2
noncomputable def c3003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3003t⟩
theorem c3003t_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003t.values = true := by
  decide +kernel
noncomputable def c3003 : VerifiedNonhalting4 := ⟨c3003M,
  GhostNGram.check_neverHalts c3003M c3003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3003t_closed)⟩
noncomputable def c3004M : Machine 4 := unpackMachine4 24405447467
noncomputable def c3004tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c800313c0c4303200cf000fc00003c000000f003fc
noncomputable def c3004tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcf03f003fc30ff00f0c0fc30c03830ce3c00c303f
noncomputable def c3004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c3004tl c3004tr
noncomputable def c3004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3004t⟩
theorem c3004tl_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tl.values = true := by
  decide +kernel
theorem c3004tr_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tr.values = true := by
  decide +kernel
theorem c3004t_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c3004tl c3004tr (by decide +kernel) c3004tl_closed c3004tr_closed
noncomputable def c3004 : VerifiedNonhalting4 := ⟨c3004M,
  GhostNGram.check_neverHalts c3004M c3004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3004t_closed)⟩
noncomputable def c3005M : Machine 4 := unpackMachine4 24437447467
noncomputable def c3005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0f200000fc00c4c3e
noncomputable def c3005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3005t⟩
theorem c3005t_closed : every (GhostNGram.checkLocal c3005M c3005S 1) c3005t.values = true := by
  decide +kernel
noncomputable def c3005 : VerifiedNonhalting4 := ⟨c3005M,
  GhostNGram.check_neverHalts c3005M c3005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3005t_closed)⟩
noncomputable def c3006M : Machine 4 := unpackMachine4 24386247487
noncomputable def c3006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0cc3f00c400003f00f2
noncomputable def c3006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3006t⟩
theorem c3006t_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006t.values = true := by
  decide +kernel
noncomputable def c3006 : VerifiedNonhalting4 := ⟨c3006M,
  GhostNGram.check_neverHalts c3006M c3006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3006t_closed)⟩
noncomputable def c3007M : Machine 4 := unpackMachine4 24450255367
noncomputable def c3007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3332c0c8332cf370cd0f34032c034031c0c40cc000000c0f300cd
noncomputable def c3007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffc3ffc3f03fccff3f0c3c3cf0cc03c3c8cf2330cc3f
noncomputable def c3007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3007tl c3007tr
noncomputable def c3007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3007t⟩
theorem c3007tl_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007tl.values = true := by
  decide +kernel
theorem c3007tr_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007tr.values = true := by
  decide +kernel
theorem c3007t_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3007tl c3007tr (by decide +kernel) c3007tl_closed c3007tr_closed
noncomputable def c3007 : VerifiedNonhalting4 := ⟨c3007M,
  GhostNGram.check_neverHalts c3007M c3007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3007t_closed)⟩
noncomputable def c3008M : Machine 4 := unpackMachine4 24450255427
noncomputable def c3008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f20f0cc3f00c400d0000c0000f00cd
noncomputable def c3008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3008t⟩
theorem c3008t_closed : every (GhostNGram.checkLocal c3008M c3008S 1) c3008t.values = true := by
  decide +kernel
noncomputable def c3008 : VerifiedNonhalting4 := ⟨c3008M,
  GhostNGram.check_neverHalts c3008M c3008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3008t_closed)⟩
noncomputable def c3009M : Machine 4 := unpackMachine4 24450255487
noncomputable def c3009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0c40cd0f343fc000003c03f0031
noncomputable def c3009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffc3f300c3c330fc0ff
noncomputable def c3009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3009tl c3009tr
noncomputable def c3009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3009t⟩
theorem c3009tl_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009tl.values = true := by
  decide +kernel
theorem c3009tr_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009tr.values = true := by
  decide +kernel
theorem c3009t_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3009tl c3009tr (by decide +kernel) c3009tl_closed c3009tr_closed
noncomputable def c3009 : VerifiedNonhalting4 := ⟨c3009M,
  GhostNGram.check_neverHalts c3009M c3009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3009t_closed)⟩
noncomputable def c3010M : Machine 4 := unpackMachine4 24453471207
noncomputable def c3010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0f20000031033400e
noncomputable def c3010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3010t⟩
theorem c3010t_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010t.values = true := by
  decide +kernel
noncomputable def c3010 : VerifiedNonhalting4 := ⟨c3010M,
  GhostNGram.check_neverHalts c3010M c3010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3010t_closed)⟩
noncomputable def c3011M : Machine 4 := unpackMachine4 24469471207
noncomputable def c3011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0f20000031033400e
noncomputable def c3011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3011t⟩
theorem c3011t_closed : every (GhostNGram.checkLocal c3011M c3011S 1) c3011t.values = true := by
  decide +kernel
noncomputable def c3011 : VerifiedNonhalting4 := ⟨c3011M,
  GhostNGram.check_neverHalts c3011M c3011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3011t_closed)⟩
noncomputable def c3012M : Machine 4 := unpackMachine4 24501471207
noncomputable def c3012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff0cf83c330fc0cd03c803100000c00cc403e
noncomputable def c3012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c3012t⟩
theorem c3012t_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012t.values = true := by
  decide +kernel
noncomputable def c3012 : VerifiedNonhalting4 := ⟨c3012M,
  GhostNGram.check_neverHalts c3012M c3012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3012t_closed)⟩
noncomputable def c3013M : Machine 4 := unpackMachine4 24517447247
noncomputable def c3013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0f2000000c00c40ce
noncomputable def c3013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3013t⟩
theorem c3013t_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013t.values = true := by
  decide +kernel
noncomputable def c3013 : VerifiedNonhalting4 := ⟨c3013M,
  GhostNGram.check_neverHalts c3013M c3013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3013t_closed)⟩
noncomputable def c3014M : Machine 4 := unpackMachine4 24517447447
noncomputable def c3014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03383c330fcc31000003c00c40f2
noncomputable def c3014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3014t⟩
theorem c3014t_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014t.values = true := by
  decide +kernel
noncomputable def c3014 : VerifiedNonhalting4 := ⟨c3014M,
  GhostNGram.check_neverHalts c3014M c3014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3014t_closed)⟩
noncomputable def c3015M : Machine 4 := unpackMachine4 24520655207
noncomputable def c3015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0f2000003100340ce
noncomputable def c3015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3015t⟩
theorem c3015t_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015t.values = true := by
  decide +kernel
noncomputable def c3015 : VerifiedNonhalting4 := ⟨c3015M,
  GhostNGram.check_neverHalts c3015M c3015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3015t_closed)⟩
noncomputable def c3016M : Machine 4 := unpackMachine4 24520735207
noncomputable def c3016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03383c330fc03d0000c0000c40f2
noncomputable def c3016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3016t⟩
theorem c3016t_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016t.values = true := by
  decide +kernel
noncomputable def c3016 : VerifiedNonhalting4 := ⟨c3016M,
  GhostNGram.check_neverHalts c3016M c3016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3016t_closed)⟩
noncomputable def c3017M : Machine 4 := unpackMachine4 24549447227
noncomputable def c3017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0fe0f0cc3f00c4c31000300030300f2
noncomputable def c3017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3017t⟩
theorem c3017t_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017t.values = true := by
  decide +kernel
noncomputable def c3017 : VerifiedNonhalting4 := ⟨c3017M,
  GhostNGram.check_neverHalts c3017M c3017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3017t_closed)⟩
noncomputable def c3018M : Machine 4 := unpackMachine4 24549447267
noncomputable def c3018t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff300300f0c303f300c800f200000300c000c400fe
noncomputable def c3018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c3018t⟩
theorem c3018t_closed : every (GhostNGram.checkLocal c3018M c3018S 2) c3018t.values = true := by
  decide +kernel
noncomputable def c3018 : VerifiedNonhalting4 := ⟨c3018M,
  GhostNGram.check_neverHalts c3018M c3018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3018t_closed)⟩
noncomputable def c3019M : Machine 4 := unpackMachine4 24549447287
noncomputable def c3019tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fe303f8c0f2003cb00f2003fb0031c00cb300c00000300c000c4c032
noncomputable def c3019tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03fcc0ff0c0ff303f003fcc3c30cf0c03c30c00f3003c0f0f33c3
noncomputable def c3019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c3019tl c3019tr
noncomputable def c3019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c3019t⟩
theorem c3019tl_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019tl.values = true := by
  decide +kernel
theorem c3019tr_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019tr.values = true := by
  decide +kernel
theorem c3019t_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c3019tl c3019tr (by decide +kernel) c3019tl_closed c3019tr_closed
noncomputable def c3019 : VerifiedNonhalting4 := ⟨c3019M,
  GhostNGram.check_neverHalts c3019M c3019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3019t_closed)⟩
noncomputable def c3020M : Machine 4 := unpackMachine4 24549447327
noncomputable def c3020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f83c330fc031000000c30300f2
noncomputable def c3020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3020t⟩
theorem c3020t_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020t.values = true := by
  decide +kernel
noncomputable def c3020 : VerifiedNonhalting4 := ⟨c3020M,
  GhostNGram.check_neverHalts c3020M c3020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3020t_closed)⟩
noncomputable def c3021M : Machine 4 := unpackMachine4 24549447447
noncomputable def c3021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff33fbcfe0f0fc3103cbc3c0000c3c00c40fe
noncomputable def c3021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3021t⟩
theorem c3021t_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021t.values = true := by
  decide +kernel
noncomputable def c3021 : VerifiedNonhalting4 := ⟨c3021M,
  GhostNGram.check_neverHalts c3021M c3021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3021t_closed)⟩
noncomputable def c3022M : Machine 4 := unpackMachine4 24549447467
noncomputable def c3022t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f003fff003003fb300300f0fc0323c0c8003100000303c300c800f2
noncomputable def c3022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c3022t⟩
theorem c3022t_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022t.values = true := by
  decide +kernel
noncomputable def c3022 : VerifiedNonhalting4 := ⟨c3022M,
  GhostNGram.check_neverHalts c3022M c3022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3022t_closed)⟩
noncomputable def c3023M : Machine 4 := unpackMachine4 24549447487
noncomputable def c3023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fec3f83fef3cb0f233c80fec0c8031c0c4cfc0000c3c3ff00f2
noncomputable def c3023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0fffc330ff3c3f00c3c33f0c0ff
noncomputable def c3023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c3023tl c3023tr
noncomputable def c3023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3023t⟩
theorem c3023tl_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023tl.values = true := by
  decide +kernel
theorem c3023tr_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023tr.values = true := by
  decide +kernel
theorem c3023t_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c3023tl c3023tr (by decide +kernel) c3023tl_closed c3023tr_closed
noncomputable def c3023 : VerifiedNonhalting4 := ⟨c3023M,
  GhostNGram.check_neverHalts c3023M c3023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3023t_closed)⟩
noncomputable def c3024M : Machine 4 := unpackMachine4 24549447527
noncomputable def c3024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfc0ff0f3c00003c030f00fc
noncomputable def c3024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3fe0cc40f203f83c3
noncomputable def c3024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c3024tl c3024tr
noncomputable def c3024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3024t⟩
theorem c3024tl_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024tl.values = true := by
  decide +kernel
theorem c3024tr_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024tr.values = true := by
  decide +kernel
theorem c3024t_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c3024tl c3024tr (by decide +kernel) c3024tl_closed c3024tr_closed
noncomputable def c3024 : VerifiedNonhalting4 := ⟨c3024M,
  GhostNGram.check_neverHalts c3024M c3024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3024t_closed)⟩
noncomputable def c3025M : Machine 4 := unpackMachine4 24549447567
noncomputable def c3025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0f20000c3c00c40fe
noncomputable def c3025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3025t⟩
theorem c3025t_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025t.values = true := by
  decide +kernel
noncomputable def c3025 : VerifiedNonhalting4 := ⟨c3025M,
  GhostNGram.check_neverHalts c3025M c3025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3025t_closed)⟩
noncomputable def c3026M : Machine 4 := unpackMachine4 24549447587
noncomputable def c3026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0f20000c3c00c40fe
noncomputable def c3026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3026t⟩
theorem c3026t_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026t.values = true := by
  decide +kernel
noncomputable def c3026 : VerifiedNonhalting4 := ⟨c3026M,
  GhostNGram.check_neverHalts c3026M c3026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3026t_closed)⟩
noncomputable def c3027M : Machine 4 := unpackMachine4 24552655207
noncomputable def c3027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0fe0f0cc3f30c4c0d000300000c40f2
noncomputable def c3027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3027t⟩
theorem c3027t_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027t.values = true := by
  decide +kernel
noncomputable def c3027 : VerifiedNonhalting4 := ⟨c3027M,
  GhostNGram.check_neverHalts c3027M c3027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3027t_closed)⟩
noncomputable def c3028M : Machine 4 := unpackMachine4 24552735207
noncomputable def c3028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f83c330fcc3d0003c0000c40f2
noncomputable def c3028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3028t⟩
theorem c3028t_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028t.values = true := by
  decide +kernel
noncomputable def c3028 : VerifiedNonhalting4 := ⟨c3028M,
  GhostNGram.check_neverHalts c3028M c3028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3028t_closed)⟩
noncomputable def c3029M : Machine 4 := unpackMachine4 25026247227
noncomputable def c3029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2c0c40f2ff333cc3f30031f3330cc333300c000000c03303cc
noncomputable def c3029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0ffff330ff3f3f3c83f33fcc0ff
noncomputable def c3029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3029tl c3029tr
noncomputable def c3029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3029t⟩
theorem c3029tl_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029tl.values = true := by
  decide +kernel
theorem c3029tr_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029tr.values = true := by
  decide +kernel
theorem c3029t_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3029tl c3029tr (by decide +kernel) c3029tl_closed c3029tr_closed
noncomputable def c3029 : VerifiedNonhalting4 := ⟨c3029M,
  GhostNGram.check_neverHalts c3029M c3029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3029t_closed)⟩
noncomputable def c3030M : Machine 4 := unpackMachine4 25026255247
noncomputable def c3030tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc000000c0333ccc
noncomputable def c3030tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c83cdcf340cdc0c400dc0370cd
noncomputable def c3030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c3030tll c3030tlr
noncomputable def c3030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fffccc3fcfcccf2f3c83f33fcc0ff
noncomputable def c3030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3030tl c3030tr
noncomputable def c3030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3030t⟩
theorem c3030tll_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030tll.values = true := by
  decide +kernel
theorem c3030tlr_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030tlr.values = true := by
  decide +kernel
theorem c3030tl_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c3030tll c3030tlr (by decide +kernel) c3030tll_closed c3030tlr_closed
theorem c3030tr_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030tr.values = true := by
  decide +kernel
theorem c3030t_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3030tl c3030tr (by decide +kernel) c3030tl_closed c3030tr_closed
noncomputable def c3030 : VerifiedNonhalting4 := ⟨c3030M,
  GhostNGram.check_neverHalts c3030M c3030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3030t_closed)⟩
noncomputable def c3031M : Machine 4 := unpackMachine4 25026271247
noncomputable def c3031tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c7f0cc000c730cc00000f0000c330f0cc
noncomputable def c3031tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c800f2c03cb0032f0034300dcc034c032
noncomputable def c3031tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c3031tll c3031tlr
noncomputable def c3031tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03ff00ff303ff303ffcfcc303f003ff33f3f0fcc33f3c0fcc3033cc0cc03f330fccf3f3
noncomputable def c3031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c3031tl c3031tr
noncomputable def c3031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3031t⟩
theorem c3031tll_closed : every (GhostNGram.checkLocal c3031M c3031S 2) c3031tll.values = true := by
  decide +kernel
theorem c3031tlr_closed : every (GhostNGram.checkLocal c3031M c3031S 2) c3031tlr.values = true := by
  decide +kernel
theorem c3031tl_closed : every (GhostNGram.checkLocal c3031M c3031S 2) c3031tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c3031tll c3031tlr (by decide +kernel) c3031tll_closed c3031tlr_closed
theorem c3031tr_closed : every (GhostNGram.checkLocal c3031M c3031S 2) c3031tr.values = true := by
  decide +kernel
theorem c3031t_closed : every (GhostNGram.checkLocal c3031M c3031S 2) c3031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c3031tl c3031tr (by decide +kernel) c3031tl_closed c3031tr_closed
noncomputable def c3031 : VerifiedNonhalting4 := ⟨c3031M,
  GhostNGram.check_neverHalts c3031M c3031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3031t_closed)⟩
noncomputable def c3032M : Machine 4 := unpackMachine4 25026295247
noncomputable def c3032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f20fccc3f00c400d0000c00333300d
noncomputable def c3032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3032t⟩
theorem c3032t_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032t.values = true := by
  decide +kernel
noncomputable def c3032 : VerifiedNonhalting4 := ⟨c3032M,
  GhostNGram.check_neverHalts c3032M c3032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3032t_closed)⟩
noncomputable def c3033M : Machine 4 := unpackMachine4 25026351247
noncomputable def c3033t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff00fcc303f3c0cff032003cbf033fc0f4c03d3c0f430cc00003f000000c73032
noncomputable def c3033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c3033t⟩
theorem c3033t_closed : every (GhostNGram.checkLocal c3033M c3033S 2) c3033t.values = true := by
  decide +kernel
noncomputable def c3033 : VerifiedNonhalting4 := ⟨c3033M,
  GhostNGram.check_neverHalts c3033M c3033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3033t_closed)⟩
noncomputable def c3034M : Machine 4 := unpackMachine4 25026375247
noncomputable def c3034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff0fcf33d03c8c3fc0f40310cc4cc000000c0333033d
noncomputable def c3034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3034t⟩
theorem c3034t_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034t.values = true := by
  decide +kernel
noncomputable def c3034 : VerifiedNonhalting4 := ⟨c3034M,
  GhostNGram.check_neverHalts c3034M c3034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3034t_closed)⟩
noncomputable def c3035M : Machine 4 := unpackMachine4 25032647267
noncomputable def c3035tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003800f2303cbc0f2fc33000310000030cc3c3330031
noncomputable def c3035tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ffcc0fc00ff303fff3f300fcc33f33cfcc303f
noncomputable def c3035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c3035tl c3035tr
noncomputable def c3035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c3035t⟩
theorem c3035tl_closed : every (GhostNGram.checkLocal c3035M c3035S 2) c3035tl.values = true := by
  decide +kernel
theorem c3035tr_closed : every (GhostNGram.checkLocal c3035M c3035S 2) c3035tr.values = true := by
  decide +kernel
theorem c3035t_closed : every (GhostNGram.checkLocal c3035M c3035S 2) c3035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c3035tl c3035tr (by decide +kernel) c3035tl_closed c3035tr_closed
noncomputable def c3035 : VerifiedNonhalting4 := ⟨c3035M,
  GhostNGram.check_neverHalts c3035M c3035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3035t_closed)⟩
noncomputable def c3036M : Machine 4 := unpackMachine4 25048647267
noncomputable def c3036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc3f3cc380ce30fc33103c80310000ccc30c700e
noncomputable def c3036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3036t⟩
theorem c3036t_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036t.values = true := by
  decide +kernel
noncomputable def c3036 : VerifiedNonhalting4 := ⟨c3036M,
  GhostNGram.check_neverHalts c3036M c3036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3036t_closed)⟩
noncomputable def c3037M : Machine 4 := unpackMachine4 25080647267
noncomputable def c3037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20fc4ff103c80310000ccc3f30cf1
noncomputable def c3037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc3f3c3f83fecff8c3f
noncomputable def c3037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3037tl c3037tr
noncomputable def c3037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3037t⟩
theorem c3037tl_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037tl.values = true := by
  decide +kernel
theorem c3037tr_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037tr.values = true := by
  decide +kernel
theorem c3037t_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3037tl c3037tr (by decide +kernel) c3037tl_closed c3037tr_closed
noncomputable def c3037 : VerifiedNonhalting4 := ⟨c3037M,
  GhostNGram.check_neverHalts c3037M c3037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3037t_closed)⟩
noncomputable def c3038M : Machine 4 := unpackMachine4 25083847267
noncomputable def c3038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe33c8ff2c0f80310000ccc3f300f2
noncomputable def c3038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c3038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c3038tl c3038tr
noncomputable def c3038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3038t⟩
theorem c3038tl_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tl.values = true := by
  decide +kernel
theorem c3038tr_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tr.values = true := by
  decide +kernel
theorem c3038t_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c3038tl c3038tr (by decide +kernel) c3038tl_closed c3038tr_closed
noncomputable def c3038 : VerifiedNonhalting4 := ⟨c3038M,
  GhostNGram.check_neverHalts c3038M c3038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3038t_closed)⟩
noncomputable def c3039M : Machine 4 := unpackMachine4 25026255287
noncomputable def c3039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccf2f3c80f2003700dc3c80313f33fcc33300003003c0cf333031
noncomputable def c3039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fc0fcc3f3fcfcf30fcf3f3ffcc0ff
noncomputable def c3039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3039tl c3039tr
noncomputable def c3039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3039t⟩
theorem c3039tl_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tl.values = true := by
  decide +kernel
theorem c3039tr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tr.values = true := by
  decide +kernel
theorem c3039t_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3039tl c3039tr (by decide +kernel) c3039tl_closed c3039tr_closed
noncomputable def c3039 : VerifiedNonhalting4 := ⟨c3039M,
  GhostNGram.check_neverHalts c3039M c3039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3039t_closed)⟩
noncomputable def c3040M : Machine 4 := unpackMachine4 25026295287
noncomputable def c3040tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd3c03030cc000c4f000000003000cc000000c
noncomputable def c3040tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00fccc03f0c0ffc0330c03400f2000cc30f3
noncomputable def c3040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c3040tl c3040tr
noncomputable def c3040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c3040t⟩
theorem c3040tl_closed : every (GhostNGram.checkLocal c3040M c3040S 2) c3040tl.values = true := by
  decide +kernel
theorem c3040tr_closed : every (GhostNGram.checkLocal c3040M c3040S 2) c3040tr.values = true := by
  decide +kernel
theorem c3040t_closed : every (GhostNGram.checkLocal c3040M c3040S 2) c3040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c3040tl c3040tr (by decide +kernel) c3040tl_closed c3040tr_closed
noncomputable def c3040 : VerifiedNonhalting4 := ⟨c3040M,
  GhostNGram.check_neverHalts c3040M c3040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3040t_closed)⟩
noncomputable def c3041M : Machine 4 := unpackMachine4 25026375287
noncomputable def c3041tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c030330ccf300fcc0cc030f0c00330030c0000033000cc3003cc0
noncomputable def c3041tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf4c33d00cc4c03df00f7cccc0f3300ccc3cc3030cc333300031
noncomputable def c3041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c3041tll c3041tlr
noncomputable def c3041trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ccccf3f03cc30f3cc3ccc033f00cc00f20ccf7333d033c8c0f3
noncomputable def c3041trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff033ff033f30cfc333f300fc303f0f3cf3cf300fcc033f
noncomputable def c3041tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c3041trl c3041trr
noncomputable def c3041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246589) c3041tl c3041tr
noncomputable def c3041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c3041t⟩
theorem c3041tll_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041tll.values = true := by
  decide +kernel
theorem c3041tlr_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041tlr.values = true := by
  decide +kernel
theorem c3041tl_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c3041tll c3041tlr (by decide +kernel) c3041tll_closed c3041tlr_closed
theorem c3041trl_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041trl.values = true := by
  decide +kernel
theorem c3041trr_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041trr.values = true := by
  decide +kernel
theorem c3041tr_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c3041trl c3041trr (by decide +kernel) c3041trl_closed c3041trr_closed
theorem c3041t_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246589) c3041tl c3041tr (by decide +kernel) c3041tl_closed c3041tr_closed
noncomputable def c3041 : VerifiedNonhalting4 := ⟨c3041M,
  GhostNGram.check_neverHalts c3041M c3041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3041t_closed)⟩
noncomputable def c3042M : Machine 4 := unpackMachine4 25026391287
noncomputable def c3042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccf2f3c80f200f703dc3c80313f33fcc33300003003c0cf333031
noncomputable def c3042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fc0fcc3f3fcfcf30fcf3f3ffcc0ff
noncomputable def c3042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3042tl c3042tr
noncomputable def c3042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3042t⟩
theorem c3042tl_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042tl.values = true := by
  decide +kernel
theorem c3042tr_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042tr.values = true := by
  decide +kernel
theorem c3042t_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3042tl c3042tr (by decide +kernel) c3042tl_closed c3042tr_closed
noncomputable def c3042 : VerifiedNonhalting4 := ⟨c3042M,
  GhostNGram.check_neverHalts c3042M c3042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3042t_closed)⟩
noncomputable def c3043M : Machine 4 := unpackMachine4 25035847367
noncomputable def c3043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330fc0f20000ccc00c430e
noncomputable def c3043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3043t⟩
theorem c3043t_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043t.values = true := by
  decide +kernel
noncomputable def c3043 : VerifiedNonhalting4 := ⟨c3043M,
  GhostNGram.check_neverHalts c3043M c3043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3043t_closed)⟩
noncomputable def c3044M : Machine 4 := unpackMachine4 25067847367
noncomputable def c3044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8cf23fc80310000ccc3f300f2
noncomputable def c3044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c3044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3044tl c3044tr
noncomputable def c3044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3044t⟩
theorem c3044tl_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044tl.values = true := by
  decide +kernel
theorem c3044tr_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044tr.values = true := by
  decide +kernel
theorem c3044t_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3044tl c3044tr (by decide +kernel) c3044tl_closed c3044tr_closed
noncomputable def c3044 : VerifiedNonhalting4 := ⟨c3044M,
  GhostNGram.check_neverHalts c3044M c3044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3044t_closed)⟩
noncomputable def c3045M : Machine 4 := unpackMachine4 25026295427
noncomputable def c3045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0fccc3ff03400d30340f233f0c3cf0f3c000000c0000f0031
noncomputable def c3045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3045t⟩
theorem c3045t_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045t.values = true := by
  decide +kernel
noncomputable def c3045 : VerifiedNonhalting4 := ⟨c3045M,
  GhostNGram.check_neverHalts c3045M c3045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3045t_closed)⟩
noncomputable def c3046M : Machine 4 := unpackMachine4 25026303427
noncomputable def c3046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0fff0340f20fcc0310037c3c0003c0033f0c0d
noncomputable def c3046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3046t⟩
theorem c3046t_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046t.values = true := by
  decide +kernel
noncomputable def c3046 : VerifiedNonhalting4 := ⟨c3046M,
  GhostNGram.check_neverHalts c3046M c3046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3046t_closed)⟩
noncomputable def c3047M : Machine 4 := unpackMachine4 25026375427
noncomputable def c3047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff03c8c3df0f43f3f3f00fc33f0c3c0003c00f0f0031
noncomputable def c3047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3047t⟩
theorem c3047t_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047t.values = true := by
  decide +kernel
noncomputable def c3047 : VerifiedNonhalting4 := ⟨c3047M,
  GhostNGram.check_neverHalts c3047M c3047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3047t_closed)⟩
noncomputable def c3048M : Machine 4 := unpackMachine4 25026383427
noncomputable def c3048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fd00c43f130f7cfc3ff3c3c0003c0033f3ffc
noncomputable def c3048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30fc0ff33fc0f20fc8ffdf3f43fdfff43f3
noncomputable def c3048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3048tl c3048tr
noncomputable def c3048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3048t⟩
theorem c3048tl_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048tl.values = true := by
  decide +kernel
theorem c3048tr_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048tr.values = true := by
  decide +kernel
theorem c3048t_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3048tl c3048tr (by decide +kernel) c3048tl_closed c3048tr_closed
noncomputable def c3048 : VerifiedNonhalting4 := ⟨c3048M,
  GhostNGram.check_neverHalts c3048M c3048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3048t_closed)⟩
noncomputable def c3049M : Machine 4 := unpackMachine4 25026263447
noncomputable def c3049tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34031c0c4ffc0000cfcf3f3ffc
noncomputable def c3049tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb3cdff37ccdf0340cdc3343cd
noncomputable def c3049tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c3049tll c3049tlr
noncomputable def c3049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fffccc3fcfcccf2f3c83f33fcc0ff
noncomputable def c3049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3049tl c3049tr
noncomputable def c3049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3049t⟩
theorem c3049tll_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049tll.values = true := by
  decide +kernel
theorem c3049tlr_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049tlr.values = true := by
  decide +kernel
theorem c3049tl_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c3049tll c3049tlr (by decide +kernel) c3049tll_closed c3049tlr_closed
theorem c3049tr_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049tr.values = true := by
  decide +kernel
theorem c3049t_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3049tl c3049tr (by decide +kernel) c3049tl_closed c3049tr_closed
noncomputable def c3049 : VerifiedNonhalting4 := ⟨c3049M,
  GhostNGram.check_neverHalts c3049M c3049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3049t_closed)⟩
noncomputable def c3050M : Machine 4 := unpackMachine4 25026271447
noncomputable def c3050t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc00ffcc0cfc032003c803f33c034300dcc03430fc00000f000000c4c032
noncomputable def c3050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c3050t⟩
theorem c3050t_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050t.values = true := by
  decide +kernel
noncomputable def c3050 : VerifiedNonhalting4 := ⟨c3050M,
  GhostNGram.check_neverHalts c3050M c3050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3050t_closed)⟩
noncomputable def c3051M : Machine 4 := unpackMachine4 25026279447
noncomputable def c3051tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc03400f2f0034000dc0034f00d000c730fcfc3f330000000030000c3f30031
noncomputable def c3051tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03ffc0ffcc0fff3f30c0fc00fff0fcc03f3c0fcf0033f03c80033f00ccf3f3
noncomputable def c3051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c3051tl c3051tr
noncomputable def c3051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3051t⟩
theorem c3051tl_closed : every (GhostNGram.checkLocal c3051M c3051S 2) c3051tl.values = true := by
  decide +kernel
theorem c3051tr_closed : every (GhostNGram.checkLocal c3051M c3051S 2) c3051tr.values = true := by
  decide +kernel
theorem c3051t_closed : every (GhostNGram.checkLocal c3051M c3051S 2) c3051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c3051tl c3051tr (by decide +kernel) c3051tl_closed c3051tr_closed
noncomputable def c3051 : VerifiedNonhalting4 := ⟨c3051M,
  GhostNGram.check_neverHalts c3051M c3051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3051t_closed)⟩
noncomputable def c3052M : Machine 4 := unpackMachine4 25026303447
noncomputable def c3052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f20fccc3f0034c0d0000cfc00c7c0d
noncomputable def c3052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3052t⟩
theorem c3052t_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052t.values = true := by
  decide +kernel
noncomputable def c3052 : VerifiedNonhalting4 := ⟨c3052M,
  GhostNGram.check_neverHalts c3052M c3052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3052t_closed)⟩
noncomputable def c3053M : Machine 4 := unpackMachine4 25026319447
noncomputable def c3053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330ffc0d0000cfc00c40f2
noncomputable def c3053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3053t⟩
theorem c3053t_closed : every (GhostNGram.checkLocal c3053M c3053S 1) c3053t.values = true := by
  decide +kernel
noncomputable def c3053 : VerifiedNonhalting4 := ⟨c3053M,
  GhostNGram.check_neverHalts c3053M c3053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3053t_closed)⟩
noncomputable def c3054M : Machine 4 := unpackMachine4 25026335447
noncomputable def c3054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f20fccc3f00c4c3d0003c0033f3c3d
noncomputable def c3054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3054t⟩
theorem c3054t_closed : every (GhostNGram.checkLocal c3054M c3054S 1) c3054t.values = true := by
  decide +kernel
noncomputable def c3054 : VerifiedNonhalting4 := ⟨c3054M,
  GhostNGram.check_neverHalts c3054M c3054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3054t_closed)⟩
noncomputable def c3055M : Machine 4 := unpackMachine4 25026351447
noncomputable def c3055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff03cbc330fccc3df0f4cfc0003c0000c7c32
noncomputable def c3055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3055t⟩
theorem c3055t_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055t.values = true := by
  decide +kernel
noncomputable def c3055 : VerifiedNonhalting4 := ⟨c3055M,
  GhostNGram.check_neverHalts c3055M c3055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3055t_closed)⟩
noncomputable def c3056M : Machine 4 := unpackMachine4 25026359447
noncomputable def c3056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fc0f2f0cc3f300c4c3d0003c0033f3c3d
noncomputable def c3056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3056t⟩
theorem c3056t_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056t.values = true := by
  decide +kernel
noncomputable def c3056 : VerifiedNonhalting4 := ⟨c3056M,
  GhostNGram.check_neverHalts c3056M c3056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3056t_closed)⟩
noncomputable def c3057M : Machine 4 := unpackMachine4 25026375447
noncomputable def c3057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330ffc3d0000cfc00c40f2
noncomputable def c3057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3057t⟩
theorem c3057t_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057t.values = true := by
  decide +kernel
noncomputable def c3057 : VerifiedNonhalting4 := ⟨c3057M,
  GhostNGram.check_neverHalts c3057M c3057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3057t_closed)⟩
noncomputable def c3058M : Machine 4 := unpackMachine4 25026383447
noncomputable def c3058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40310000cfc3ff03f1
noncomputable def c3058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc3f3fff40f20fc8c3f
noncomputable def c3058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3058tl c3058tr
noncomputable def c3058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3058t⟩
theorem c3058tl_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058tl.values = true := by
  decide +kernel
theorem c3058tr_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058tr.values = true := by
  decide +kernel
theorem c3058t_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3058tl c3058tr (by decide +kernel) c3058tl_closed c3058tr_closed
noncomputable def c3058 : VerifiedNonhalting4 := ⟨c3058M,
  GhostNGram.check_neverHalts c3058M c3058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3058t_closed)⟩
noncomputable def c3059M : Machine 4 := unpackMachine4 25026399447
noncomputable def c3059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3f330fccfffff7c3df3f4ffc0000cfc00c40f2
noncomputable def c3059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3059t⟩
theorem c3059t_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059t.values = true := by
  decide +kernel
noncomputable def c3059 : VerifiedNonhalting4 := ⟨c3059M,
  GhostNGram.check_neverHalts c3059M c3059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3059t_closed)⟩
noncomputable def c3060M : Machine 4 := unpackMachine4 25055047467
noncomputable def c3060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330fc0f20000cfc00c7c0e
noncomputable def c3060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3060t⟩
theorem c3060t_closed : every (GhostNGram.checkLocal c3060M c3060S 1) c3060t.values = true := by
  decide +kernel
noncomputable def c3060 : VerifiedNonhalting4 := ⟨c3060M,
  GhostNGram.check_neverHalts c3060M c3060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3060t_closed)⟩
noncomputable def c3061M : Machine 4 := unpackMachine4 25077447467
noncomputable def c3061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330fc0f20000cfc00c7c3e
noncomputable def c3061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3061t⟩
theorem c3061t_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061t.values = true := by
  decide +kernel
noncomputable def c3061 : VerifiedNonhalting4 := ⟨c3061M,
  GhostNGram.check_neverHalts c3061M c3061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3061t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c3062M : Machine 4 := unpackMachine4 25083847467
noncomputable def c3062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe0fcbc3e33f80310000cfc3ff00f2
noncomputable def c3062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f3ffbffe0fcc0ff
noncomputable def c3062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3062tl c3062tr
noncomputable def c3062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3062t⟩
theorem c3062tl_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tl.values = true := by
  decide +kernel
theorem c3062tr_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tr.values = true := by
  decide +kernel
theorem c3062t_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3062tl c3062tr (by decide +kernel) c3062tl_closed c3062tr_closed
noncomputable def c3062 : VerifiedNonhalting4 := ⟨c3062M,
  GhostNGram.check_neverHalts c3062M c3062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3062t_closed)⟩
noncomputable def c3063M : Machine 4 := unpackMachine4 25087047467
noncomputable def c3063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3f330fccfff3f80f2f0f8ffc0000cfc00c7ffe
noncomputable def c3063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3063t⟩
theorem c3063t_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063t.values = true := by
  decide +kernel
noncomputable def c3063 : VerifiedNonhalting4 := ⟨c3063M,
  GhostNGram.check_neverHalts c3063M c3063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3063t_closed)⟩
noncomputable def c3064M : Machine 4 := unpackMachine4 25026247487
noncomputable def c3064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fc0f20fccffc0000cfc00c7c3f
noncomputable def c3064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3064t⟩
theorem c3064t_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064t.values = true := by
  decide +kernel
noncomputable def c3064 : VerifiedNonhalting4 := ⟨c3064M,
  GhostNGram.check_neverHalts c3064M c3064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3064t_closed)⟩
noncomputable def c3065M : Machine 4 := unpackMachine4 25090255227
noncomputable def c3065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2ff340f2f3370313334fcdcf330cc0f3300c000000c0330031
noncomputable def c3065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0ffff330ff3f3f3c83f33fcc0ff
noncomputable def c3065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3065tl c3065tr
noncomputable def c3065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3065t⟩
theorem c3065tl_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tl.values = true := by
  decide +kernel
theorem c3065tr_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tr.values = true := by
  decide +kernel
theorem c3065t_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3065tl c3065tr (by decide +kernel) c3065tl_closed c3065tr_closed
noncomputable def c3065 : VerifiedNonhalting4 := ⟨c3065M,
  GhostNGram.check_neverHalts c3065M c3065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3065t_closed)⟩
noncomputable def c3066M : Machine 4 := unpackMachine4 25090255247
noncomputable def c3066tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc43cccf300cc000000cc0330cc
noncomputable def c3066tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff37ccd00340cd33343cd
noncomputable def c3066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c3066tll c3066tlr
noncomputable def c3066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fffccc3fcfcccf2f3c83f33fcc0ff
noncomputable def c3066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3066tl c3066tr
noncomputable def c3066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3066t⟩
theorem c3066tll_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tll.values = true := by
  decide +kernel
theorem c3066tlr_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tlr.values = true := by
  decide +kernel
theorem c3066tl_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c3066tll c3066tlr (by decide +kernel) c3066tll_closed c3066tlr_closed
theorem c3066tr_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tr.values = true := by
  decide +kernel
theorem c3066t_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3066tl c3066tr (by decide +kernel) c3066tl_closed c3066tr_closed
noncomputable def c3066 : VerifiedNonhalting4 := ⟨c3066M,
  GhostNGram.check_neverHalts c3066M c3066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3066t_closed)⟩
noncomputable def c3067M : Machine 4 := unpackMachine4 25090255327
noncomputable def c3067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f20fccc3f00c400d0000c00c030ccd
noncomputable def c3067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3067t⟩
theorem c3067t_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067t.values = true := by
  decide +kernel
noncomputable def c3067 : VerifiedNonhalting4 := ⟨c3067M,
  GhostNGram.check_neverHalts c3067M c3067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3067t_closed)⟩
noncomputable def c3068M : Machine 4 := unpackMachine4 25090255527
noncomputable def c3068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff0fccccd03c8c3f0cc733c00c4cc000000c0c0f030d
noncomputable def c3068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3068t⟩
theorem c3068t_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068t.values = true := by
  decide +kernel
noncomputable def c3068 : VerifiedNonhalting4 := ⟨c3068M,
  GhostNGram.check_neverHalts c3068M c3068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3068t_closed)⟩
noncomputable def c3069M : Machine 4 := unpackMachine4 25090255567
noncomputable def c3069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23334fcd03cb3fc000303cc3f0031
noncomputable def c3069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c3069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3069tl c3069tr
noncomputable def c3069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3069t⟩
theorem c3069tl_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069tl.values = true := by
  decide +kernel
theorem c3069tr_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069tr.values = true := by
  decide +kernel
theorem c3069t_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3069tl c3069tr (by decide +kernel) c3069tl_closed c3069tr_closed
noncomputable def c3069 : VerifiedNonhalting4 := ⟨c3069M,
  GhostNGram.check_neverHalts c3069M c3069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3069t_closed)⟩
noncomputable def c3070M : Machine 4 := unpackMachine4 25141471207
noncomputable def c3070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff03e0fccc3f0c34ccd0000cc000c40f2
noncomputable def c3070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3070t⟩
theorem c3070t_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070t.values = true := by
  decide +kernel
noncomputable def c3070 : VerifiedNonhalting4 := ⟨c3070M,
  GhostNGram.check_neverHalts c3070M c3070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3070t_closed)⟩
noncomputable def c3071M : Machine 4 := unpackMachine4 25109479207
noncomputable def c3071tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4d70eb4500120137534000570eb2500000008a04000570e28100125c3ad1409880b876802635ae1da000056b87580000000040000496b875800135ae1d623a58000281
noncomputable def c3071tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x98d70ed7500000114e0a3a5d6b5ae105975ad6b85365d6b5ae10262000b5d416596b5ae14d965ad6b8536580b5ae14d960016b8416580b5ae18e9602d6b863a596b5ae1
noncomputable def c3071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1310514509) c3071tll c3071tlr
noncomputable def c3071trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38002697000f5c39a5c00039b34834c755ad70b800009b34834c74000162d31d16b5c2e002d5ad70b800b16b5c2e4c7400170b809b00b5c2e026c5ad70b809b56b5c2e
noncomputable def c3071trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1201763ac004e1dd8eb002d5ae16ec09b56b85bb4c755ae16ec00b16b85bb026c5ae16ec09d570eeb70001873667c09d0002eb7026c02e16ed31d16b85bb
noncomputable def c3071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 317855) c3071trl c3071trr
noncomputable def c3071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102519682) c3071tl c3071tr
noncomputable def c3071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xad705ae005c56b52d6a02d6b8761cd009a00140010000), (unpackWindows 6 3 5 0x131d0136002c04c40048000), c3071t⟩
theorem c3071tll_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071tll.values = true := by
  decide +kernel
theorem c3071tlr_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071tlr.values = true := by
  decide +kernel
theorem c3071tl_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1310514509) c3071tll c3071tlr (by decide +kernel) c3071tll_closed c3071tlr_closed
theorem c3071trl_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071trl.values = true := by
  decide +kernel
theorem c3071trr_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071trr.values = true := by
  decide +kernel
theorem c3071tr_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 317855) c3071trl c3071trr (by decide +kernel) c3071trl_closed c3071trr_closed
theorem c3071t_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102519682) c3071tl c3071tr (by decide +kernel) c3071tl_closed c3071tr_closed
noncomputable def c3071 : VerifiedNonhalting4 := ⟨c3071M,
  GhostNGram.check_neverHalts c3071M c3071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3071t_closed)⟩
noncomputable def c3072M : Machine 4 := unpackMachine4 25141479207
noncomputable def c3072tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c370f0dcc0c4f00dfc037f3c0000c733c00000033c03cf030031
noncomputable def c3072tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2c03cb30cd3c337f0cd3fc37ff0df3c343f0dcfc3430cd
noncomputable def c3072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c3072tll c3072tlr
noncomputable def c3072trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcfc3f3fc3cc03f3c0fcc30f3cc3cfc0fef03c8c0fef00ccf0f3
noncomputable def c3072trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fff03ff303f003ff00ff300ffc03fccfccf3f3fcfcc303f
noncomputable def c3072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c3072trl c3072trr
noncomputable def c3072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c3072tl c3072tr
noncomputable def c3072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3072t⟩
theorem c3072tll_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tll.values = true := by
  decide +kernel
theorem c3072tlr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tlr.values = true := by
  decide +kernel
theorem c3072tl_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c3072tll c3072tlr (by decide +kernel) c3072tll_closed c3072tlr_closed
theorem c3072trl_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072trl.values = true := by
  decide +kernel
theorem c3072trr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072trr.values = true := by
  decide +kernel
theorem c3072tr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c3072trl c3072trr (by decide +kernel) c3072trl_closed c3072trr_closed
theorem c3072t_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c3072tl c3072tr (by decide +kernel) c3072tl_closed c3072tr_closed
noncomputable def c3072 : VerifiedNonhalting4 := ⟨c3072M,
  GhostNGram.check_neverHalts c3072M c3072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3072t_closed)⟩
noncomputable def c3073M : Machine 4 := unpackMachine4 25090295267
noncomputable def c3073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330fcccd000030c00c40f2
noncomputable def c3073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3073t⟩
theorem c3073t_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073t.values = true := by
  decide +kernel
noncomputable def c3073 : VerifiedNonhalting4 := ⟨c3073M,
  GhostNGram.check_neverHalts c3073M c3073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3073t_closed)⟩
noncomputable def c3074M : Machine 4 := unpackMachine4 25090295467
noncomputable def c3074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc80f233c8ccd000033c00c4fcd
noncomputable def c3074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c3074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3074tl c3074tr
noncomputable def c3074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3074t⟩
theorem c3074tl_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tl.values = true := by
  decide +kernel
theorem c3074tr_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tr.values = true := by
  decide +kernel
theorem c3074t_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3074tl c3074tr (by decide +kernel) c3074tl_closed c3074tr_closed
noncomputable def c3074 : VerifiedNonhalting4 := ⟨c3074M,
  GhostNGram.check_neverHalts c3074M c3074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3074t_closed)⟩
noncomputable def c3075M : Machine 4 := unpackMachine4 25090335327
noncomputable def c3075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f20fccc3ff030031000000c3030cfd
noncomputable def c3075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3075t⟩
theorem c3075t_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075t.values = true := by
  decide +kernel
noncomputable def c3075 : VerifiedNonhalting4 := ⟨c3075M,
  GhostNGram.check_neverHalts c3075M c3075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3075t_closed)⟩
noncomputable def c3076M : Machine 4 := unpackMachine4 25090335527
noncomputable def c3076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3f3c00003c0f0f0cfc
noncomputable def c3076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc0f20cc4cfd3ff43f3
noncomputable def c3076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c3076tl c3076tr
noncomputable def c3076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3076t⟩
theorem c3076tl_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076tl.values = true := by
  decide +kernel
theorem c3076tr_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076tr.values = true := by
  decide +kernel
theorem c3076t_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c3076tl c3076tr (by decide +kernel) c3076tl_closed c3076tr_closed
noncomputable def c3076 : VerifiedNonhalting4 := ⟨c3076M,
  GhostNGram.check_neverHalts c3076M c3076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3076t_closed)⟩
noncomputable def c3077M : Machine 4 := unpackMachine4 25090359207
noncomputable def c3077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fc0f20fcccfd00000313ff7c3f
noncomputable def c3077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3077t⟩
theorem c3077t_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077t.values = true := by
  decide +kernel
noncomputable def c3077 : VerifiedNonhalting4 := ⟨c3077M,
  GhostNGram.check_neverHalts c3077M c3077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3077t_closed)⟩
noncomputable def c3078M : Machine 4 := unpackMachine4 25090375427
noncomputable def c3078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f330fccfd30f7c3d03c83fc33f3cfcf0f0000f000c3c03f0031
noncomputable def c3078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3078t⟩
theorem c3078t_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078t.values = true := by
  decide +kernel
noncomputable def c3078 : VerifiedNonhalting4 := ⟨c3078M,
  GhostNGram.check_neverHalts c3078M c3078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3078t_closed)⟩
noncomputable def c3079M : Machine 4 := unpackMachine4 25157447247
noncomputable def c3079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c338c0f2f03c830ce000c7003100000c00cf003000f2
noncomputable def c3079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ffcc0fc00ff303fff3f300fcc33f33cfcc303f
noncomputable def c3079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c3079tl c3079tr
noncomputable def c3079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c3079t⟩
theorem c3079tl_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079tl.values = true := by
  decide +kernel
theorem c3079tr_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079tr.values = true := by
  decide +kernel
theorem c3079t_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c3079tl c3079tr (by decide +kernel) c3079tl_closed c3079tr_closed
noncomputable def c3079 : VerifiedNonhalting4 := ⟨c3079M,
  GhostNGram.check_neverHalts c3079M c3079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3079t_closed)⟩
noncomputable def c3080M : Machine 4 := unpackMachine4 25157447447
noncomputable def c3080tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c40031c00c4c03c00000003cc00f3c03c
noncomputable def c3080tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033b00ce3033bc0f2003cb00f2303c800ce
noncomputable def c3080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c3080tll c3080tlr
noncomputable def c3080trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccc3f3f0fcc03f3cc338f0cefc33b03f3
noncomputable def c3080trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ff00ff303ff303f3cfcff3f30c0fc00ff
noncomputable def c3080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c3080trl c3080trr
noncomputable def c3080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c3080tl c3080tr
noncomputable def c3080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3080t⟩
theorem c3080tll_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080tll.values = true := by
  decide +kernel
theorem c3080tlr_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080tlr.values = true := by
  decide +kernel
theorem c3080tl_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c3080tll c3080tlr (by decide +kernel) c3080tll_closed c3080tlr_closed
theorem c3080trl_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080trl.values = true := by
  decide +kernel
theorem c3080trr_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080trr.values = true := by
  decide +kernel
theorem c3080tr_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c3080trl c3080trr (by decide +kernel) c3080trl_closed c3080trr_closed
theorem c3080t_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c3080tl c3080tr (by decide +kernel) c3080tl_closed c3080tr_closed
noncomputable def c3080 : VerifiedNonhalting4 := ⟨c3080M,
  GhostNGram.check_neverHalts c3080M c3080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3080t_closed)⟩
noncomputable def c3081M : Machine 4 := unpackMachine4 25160695207
noncomputable def c3081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccce0fccc3f003700d0000c0000c40f2
noncomputable def c3081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3081t⟩
theorem c3081t_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081t.values = true := by
  decide +kernel
noncomputable def c3081 : VerifiedNonhalting4 := ⟨c3081M,
  GhostNGram.check_neverHalts c3081M c3081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3081t_closed)⟩
noncomputable def c3082M : Machine 4 := unpackMachine4 25160735207
noncomputable def c3082t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0c33803f30c0fcc03d000033000000c400f2
noncomputable def c3082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c3082t⟩
theorem c3082t_closed : every (GhostNGram.checkLocal c3082M c3082S 2) c3082t.values = true := by
  decide +kernel
noncomputable def c3082 : VerifiedNonhalting4 := ⟨c3082M,
  GhostNGram.check_neverHalts c3082M c3082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3082t_closed)⟩
noncomputable def c3083M : Machine 4 := unpackMachine4 25160775207
noncomputable def c3083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff0fcc0f23338c3f0cf4331c0f4cc000000c000c733d
noncomputable def c3083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3083t⟩
theorem c3083t_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083t.values = true := by
  decide +kernel
noncomputable def c3083 : VerifiedNonhalting4 := ⟨c3083M,
  GhostNGram.check_neverHalts c3083M c3083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3083t_closed)⟩
noncomputable def c3084M : Machine 4 := unpackMachine4 25173447367
noncomputable def c3084tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323c33f0c00c7c0c000000c303030c
noncomputable def c3084tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce303bc0efc3bff2fcc80f2f3c800e
noncomputable def c3084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3084tll c3084tlr
noncomputable def c3084trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fccfcf30fcfc333f3bfce30ccf33
noncomputable def c3084trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c3084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3084trl c3084trr
noncomputable def c3084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c3084tl c3084tr
noncomputable def c3084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3084t⟩
theorem c3084tll_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tll.values = true := by
  decide +kernel
theorem c3084tlr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tlr.values = true := by
  decide +kernel
theorem c3084tl_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3084tll c3084tlr (by decide +kernel) c3084tll_closed c3084tlr_closed
theorem c3084trl_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084trl.values = true := by
  decide +kernel
theorem c3084trr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084trr.values = true := by
  decide +kernel
theorem c3084tr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3084trl c3084trr (by decide +kernel) c3084trl_closed c3084trr_closed
theorem c3084t_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c3084tl c3084tr (by decide +kernel) c3084tl_closed c3084tr_closed
noncomputable def c3084 : VerifiedNonhalting4 := ⟨c3084M,
  GhostNGram.check_neverHalts c3084M c3084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3084t_closed)⟩
noncomputable def c3085M : Machine 4 := unpackMachine4 25189447227
noncomputable def c3085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0fff3f80fe33f83f3f0c403130c4c0c0003000f0300f2
noncomputable def c3085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3085t⟩
theorem c3085t_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085t.values = true := by
  decide +kernel
noncomputable def c3085 : VerifiedNonhalting4 := ⟨c3085M,
  GhostNGram.check_neverHalts c3085M c3085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3085t_closed)⟩
noncomputable def c3086M : Machine 4 := unpackMachine4 25189447267
noncomputable def c3086t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f003fff0330c3fb303300fccf032fc0c8003100000f00cf00c800f2
noncomputable def c3086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c3086t⟩
theorem c3086t_closed : every (GhostNGram.checkLocal c3086M c3086S 2) c3086t.values = true := by
  decide +kernel
noncomputable def c3086 : VerifiedNonhalting4 := ⟨c3086M,
  GhostNGram.check_neverHalts c3086M c3086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3086t_closed)⟩
noncomputable def c3087M : Machine 4 := unpackMachine4 25189447287
noncomputable def c3087t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f003fff033f00ccf03300fcff032003c8003100000f00ccc0c830fe
noncomputable def c3087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c3087t⟩
theorem c3087t_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087t.values = true := by
  decide +kernel
noncomputable def c3087 : VerifiedNonhalting4 := ⟨c3087M,
  GhostNGram.check_neverHalts c3087M c3087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3087t_closed)⟩
noncomputable def c3088M : Machine 4 := unpackMachine4 25189447327
noncomputable def c3088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfe0fccc3ff030031000000c30300f2
noncomputable def c3088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3088t⟩
theorem c3088t_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088t.values = true := by
  decide +kernel
noncomputable def c3088 : VerifiedNonhalting4 := ⟨c3088M,
  GhostNGram.check_neverHalts c3088M c3088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3088t_closed)⟩
noncomputable def c3089M : Machine 4 := unpackMachine4 25189447387
noncomputable def c3089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330fc0f20003c0c00c4cfe
noncomputable def c3089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3089t⟩
theorem c3089t_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089t.values = true := by
  decide +kernel
noncomputable def c3089 : VerifiedNonhalting4 := ⟨c3089M,
  GhostNGram.check_neverHalts c3089M c3089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3089t_closed)⟩
noncomputable def c3090M : Machine 4 := unpackMachine4 25189447447
noncomputable def c3090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcfe0fccc3ff0c40f20003c3c00c4cfe
noncomputable def c3090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3090t⟩
theorem c3090t_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090t.values = true := by
  decide +kernel
noncomputable def c3090 : VerifiedNonhalting4 := ⟨c3090M,
  GhostNGram.check_neverHalts c3090M c3090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3090t_closed)⟩
noncomputable def c3091M : Machine 4 := unpackMachine4 25189447467
noncomputable def c3091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc330fccc3ff0c80f20003c3c00c4cfe
noncomputable def c3091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3091t⟩
theorem c3091t_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091t.values = true := by
  decide +kernel
noncomputable def c3091 : VerifiedNonhalting4 := ⟨c3091M,
  GhostNGram.check_neverHalts c3091M c3091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3091t_closed)⟩
noncomputable def c3092M : Machine 4 := unpackMachine4 25189447487
noncomputable def c3092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc330fccc3ff0c80f20003c3c00c4cfe
noncomputable def c3092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3092t⟩
theorem c3092t_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092t.values = true := by
  decide +kernel
noncomputable def c3092 : VerifiedNonhalting4 := ⟨c3092M,
  GhostNGram.check_neverHalts c3092M c3092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3092t_closed)⟩
noncomputable def c3093M : Machine 4 := unpackMachine4 25189447527
noncomputable def c3093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3f3c00003c0f0f0cfc
noncomputable def c3093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcffe0cc40f233f83f3
noncomputable def c3093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c3093tl c3093tr
noncomputable def c3093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3093t⟩
theorem c3093tl_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tl.values = true := by
  decide +kernel
theorem c3093tr_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tr.values = true := by
  decide +kernel
theorem c3093t_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c3093tl c3093tr (by decide +kernel) c3093tl_closed c3093tr_closed
noncomputable def c3093 : VerifiedNonhalting4 := ⟨c3093M,
  GhostNGram.check_neverHalts c3093M c3093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3093t_closed)⟩
noncomputable def c3094M : Machine 4 := unpackMachine4 25189447567
noncomputable def c3094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330fc0f20003c3c00c4cfe
noncomputable def c3094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3094t⟩
theorem c3094t_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094t.values = true := by
  decide +kernel
noncomputable def c3094 : VerifiedNonhalting4 := ⟨c3094M,
  GhostNGram.check_neverHalts c3094M c3094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3094t_closed)⟩
noncomputable def c3095M : Machine 4 := unpackMachine4 25189447587
noncomputable def c3095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3f330fccff33f803103cbcfc0003c3cfff0ffe
noncomputable def c3095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3095t⟩
theorem c3095t_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095t.values = true := by
  decide +kernel
noncomputable def c3095 : VerifiedNonhalting4 := ⟨c3095M,
  GhostNGram.check_neverHalts c3095M c3095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3095t_closed)⟩
noncomputable def c3096M : Machine 4 := unpackMachine4 25192655207
noncomputable def c3096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0fff3f80fe33f83f3f037c313034031000300030c40f2
noncomputable def c3096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3096t⟩
theorem c3096t_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096t.values = true := by
  decide +kernel
noncomputable def c3096 : VerifiedNonhalting4 := ⟨c3096M,
  GhostNGram.check_neverHalts c3096M c3096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3096t_closed)⟩
noncomputable def c3097M : Machine 4 := unpackMachine4 25192735207
noncomputable def c3097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfe0fccc3f30f7c3d0003c0000c40f2
noncomputable def c3097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3097t⟩
theorem c3097t_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097t.values = true := by
  decide +kernel
noncomputable def c3097 : VerifiedNonhalting4 := ⟨c3097M,
  GhostNGram.check_neverHalts c3097M c3097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3097t_closed)⟩
noncomputable def c3098M : Machine 4 := unpackMachine4 25205447367
noncomputable def c3098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cf83310cc80f20f30fcc00000c03330031
noncomputable def c3098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcff330fcf3ffff8cf333fbcfe3ff83f3
noncomputable def c3098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3098tl c3098tr
noncomputable def c3098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3098t⟩
theorem c3098tl_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tl.values = true := by
  decide +kernel
theorem c3098tr_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tr.values = true := by
  decide +kernel
theorem c3098t_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3098tl c3098tr (by decide +kernel) c3098tl_closed c3098tr_closed
noncomputable def c3098 : VerifiedNonhalting4 := ⟨c3098M,
  GhostNGram.check_neverHalts c3098M c3098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3098t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
