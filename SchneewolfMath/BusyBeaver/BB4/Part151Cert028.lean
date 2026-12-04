import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c2813M : Machine 4 := unpackMachine4 21071044677
noncomputable def c2813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7cfc03c40fc00c00f030f0cfc
noncomputable def c2813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc03303bc0ec00fc03
noncomputable def c2813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2813tl c2813tr
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2813t⟩
theorem c2813tl_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tl.values = true := by
  decide +kernel
theorem c2813tr_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tr.values = true := by
  decide +kernel
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2813tl c2813tr (by decide +kernel) c2813tl_closed c2813tr_closed
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 21077444677
noncomputable def c2814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f3038c32f0cbc0ef3f00fc33f0c3c00c003cf0f00f1
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2814t⟩
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814t.values = true := by
  decide +kernel
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 21083844677
noncomputable def c2815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f3f00f10fc40fc00c00f030f0cfc
noncomputable def c2815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc030038c0ef03bc03
noncomputable def c2815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2815tl c2815tr
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2815t⟩
theorem c2815tl_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815tl.values = true := by
  decide +kernel
theorem c2815tr_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815tr.values = true := by
  decide +kernel
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2815tl c2815tr (by decide +kernel) c2815tl_closed c2815tr_closed
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 21087044677
noncomputable def c2816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3ff03bc32303bc0303c4cfcf3f0c3c00c00f003f03f1
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2816t⟩
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  decide +kernel
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 21099844677
noncomputable def c2817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc3ef00fcfc03c40fc00c0c3c33f3c32
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2817t⟩
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  decide +kernel
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 21103044677
noncomputable def c2818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc3ef00fcfc03c40fc00c0c3c33f3c32
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2818t⟩
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  decide +kernel
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 21109444677
noncomputable def c2819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc3ef00fcfc03c40fc00c0c3c33f3c32
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2819t⟩
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  decide +kernel
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 21115844677
noncomputable def c2820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f80f1f0c83f233f3cfc00c0c3c03f03fc
noncomputable def c2820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3ff0fccff3ffbffe33fbcfe0ffbc03
noncomputable def c2820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2820tl c2820tr
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2820t⟩
theorem c2820tl_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tl.values = true := by
  decide +kernel
theorem c2820tr_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tr.values = true := by
  decide +kernel
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2820tl c2820tr (by decide +kernel) c2820tl_closed c2820tr_closed
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 21119044677
noncomputable def c2821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3230f80f13ff3ffc0fc4cfcf3f0c3c00c03f003f03fc
noncomputable def c2821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc0330fcffe33fbcfefffbc3f
noncomputable def c2821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2821tl c2821tr
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2821t⟩
theorem c2821tl_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tl.values = true := by
  decide +kernel
theorem c2821tr_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tr.values = true := by
  decide +kernel
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2821tl c2821tr (by decide +kernel) c2821tl_closed c2821tr_closed
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 22338292677
noncomputable def c2822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f10334ccd0cf0f3c00c033030f3f3c
noncomputable def c2822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3ff00ff03fcc8cf2f3cbcc3
noncomputable def c2822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2822tl c2822tr
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2822t⟩
theorem c2822tl_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tl.values = true := by
  decide +kernel
theorem c2822tr_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tr.values = true := by
  decide +kernel
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2822tl c2822tr (by decide +kernel) c2822tl_closed c2822tr_closed
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 22338316677
noncomputable def c2823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbccdf0cbf3203c40cd00c0c3c3cf0ccd
noncomputable def c2823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcc3f00c303fc0cc3f
noncomputable def c2823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c2823tl c2823tr
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2823t⟩
theorem c2823tl_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tl.values = true := by
  decide +kernel
theorem c2823tr_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tr.values = true := by
  decide +kernel
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c2823tl c2823tr (by decide +kernel) c2823tl_closed c2823tr_closed
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 23637444677
noncomputable def c2824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f1f0cbf320cf0f3c00c033030f3f3c
noncomputable def c2824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3ff00ff030338ccef33bcc3
noncomputable def c2824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2824tl c2824tr
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2824t⟩
theorem c2824tl_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tl.values = true := by
  decide +kernel
theorem c2824tr_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tr.values = true := by
  decide +kernel
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2824tl c2824tr (by decide +kernel) c2824tl_closed c2824tr_closed
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 23669444677
noncomputable def c2825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f133f3cfc00c03f030f03fc
noncomputable def c2825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffffbc0330ffcfef0f80fe33f8ffe
noncomputable def c2825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2825tl c2825tr
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2825t⟩
theorem c2825tl_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825tl.values = true := by
  decide +kernel
theorem c2825tr_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825tr.values = true := by
  decide +kernel
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2825tl c2825tr (by decide +kernel) c2825tl_closed c2825tr_closed
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 757468677
noncomputable def c2826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f13ff0cfcf3f3ffcffc03f03fc0cf000c3c30f3c0c3c
noncomputable def c2826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ffb0fef3fb3fef0fbc32c0f8fcdf3343cdff340fe
noncomputable def c2826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2826tl c2826tr
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2826t⟩
theorem c2826tl_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tl.values = true := by
  decide +kernel
theorem c2826tr_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tr.values = true := by
  decide +kernel
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2826tl c2826tr (by decide +kernel) c2826tl_closed c2826tr_closed
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 1986292677
noncomputable def c2827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10cf0f3cfcf0c3c00c3030f0c3c3c
noncomputable def c2827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0cfc32f3c4ccdf334cf2
noncomputable def c2827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2827tl c2827tr
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2827t⟩
theorem c2827tl_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827tl.values = true := by
  decide +kernel
theorem c2827tr_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827tr.values = true := by
  decide +kernel
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2827tl c2827tr (by decide +kernel) c2827tl_closed c2827tr_closed
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 3266292677
noncomputable def c2828tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33c0c0f3303c00cf0f330000c33030fc0c3f330
noncomputable def c2828tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cdf03c7ccf1f0337c031cccf0f33cfccf000f1
noncomputable def c2828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c2828tll c2828tlr
noncomputable def c2828trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f20c3cb30f23c3cbfccd0f3373ccd3f334f032
noncomputable def c2828trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3ff00f3cc3ff033cf3c8fcf2ff3c8f00f
noncomputable def c2828tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2828trl c2828trr
noncomputable def c2828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2828tl c2828tr
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2828t⟩
theorem c2828tll_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tll.values = true := by
  decide +kernel
theorem c2828tlr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tlr.values = true := by
  decide +kernel
theorem c2828tl_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c2828tll c2828tlr (by decide +kernel) c2828tll_closed c2828tlr_closed
theorem c2828trl_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828trl.values = true := by
  decide +kernel
theorem c2828trr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828trr.values = true := by
  decide +kernel
theorem c2828tr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2828trl c2828trr (by decide +kernel) c2828trl_closed c2828trr_closed
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2828tl c2828tr (by decide +kernel) c2828tl_closed c2828tr_closed
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 4546292677
noncomputable def c2829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cf3f3c03c433c00c3c3030f333c
noncomputable def c2829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33f0cccf2f337032f0cbcf2
noncomputable def c2829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2829tl c2829tr
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2829t⟩
theorem c2829tl_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tl.values = true := by
  decide +kernel
theorem c2829tr_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tr.values = true := by
  decide +kernel
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2829tl c2829tr (by decide +kernel) c2829tl_closed c2829tr_closed
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 5826292677
noncomputable def c2830tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33c0c0f3303c00cf0f330000c33030fc0c3f330
noncomputable def c2830tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccd3c337f0cd0f33400f1cccf0f33cfccf3c0cd
noncomputable def c2830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c2830tll c2830tlr
noncomputable def c2830trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf2fc3c83cf2cf3cb30f2ff334f0320c3c8f0f2
noncomputable def c2830trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3ff00f3cc3fccf3f00cff033f03ccf00f
noncomputable def c2830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c2830trl c2830trr
noncomputable def c2830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2830tl c2830tr
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2830t⟩
theorem c2830tll_closed : every (GhostNGram.checkLocal c2830M c2830S 2) c2830tll.values = true := by
  decide +kernel
theorem c2830tlr_closed : every (GhostNGram.checkLocal c2830M c2830S 2) c2830tlr.values = true := by
  decide +kernel
theorem c2830tl_closed : every (GhostNGram.checkLocal c2830M c2830S 2) c2830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c2830tll c2830tlr (by decide +kernel) c2830tll_closed c2830tlr_closed
theorem c2830trl_closed : every (GhostNGram.checkLocal c2830M c2830S 2) c2830trl.values = true := by
  decide +kernel
theorem c2830trr_closed : every (GhostNGram.checkLocal c2830M c2830S 2) c2830trr.values = true := by
  decide +kernel
theorem c2830tr_closed : every (GhostNGram.checkLocal c2830M c2830S 2) c2830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c2830trl c2830trr (by decide +kernel) c2830trl_closed c2830trr_closed
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 2) c2830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2830tl c2830tr (by decide +kernel) c2830tl_closed c2830tr_closed
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 8386292677
noncomputable def c2831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff3cbc33f0c8ccdf334cf2fcf033c3cf0c3c00c3c30f0f00f1
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2831t⟩
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  decide +kernel
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 9666292677
noncomputable def c2832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10cf0f3cfcf0c3c00c3c3000f3c3c
noncomputable def c2832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cbcf2f0ccc32f034ccdf337c32
noncomputable def c2832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2832tl c2832tr
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2832t⟩
theorem c2832tl_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tl.values = true := by
  decide +kernel
theorem c2832tr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tr.values = true := by
  decide +kernel
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2832tl c2832tr (by decide +kernel) c2832tl_closed c2832tr_closed
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 12226292677
noncomputable def c2833tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf100334f33cfccf000f100cc0303c000c03030fc0c0333c
noncomputable def c2833tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03c000f0c03cf00ffc3c80033fc334f0323c3cbf033
noncomputable def c2833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2833tl c2833tr
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2833t⟩
theorem c2833tl_closed : every (GhostNGram.checkLocal c2833M c2833S 2) c2833tl.values = true := by
  decide +kernel
theorem c2833tr_closed : every (GhostNGram.checkLocal c2833M c2833S 2) c2833tr.values = true := by
  decide +kernel
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 2) c2833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2833tl c2833tr (by decide +kernel) c2833tl_closed c2833tr_closed
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 14786292677
noncomputable def c2834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f33cbccdf0cbcf203c4f3cfcf0c3c00c3c300cf0ccd
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2834t⟩
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  decide +kernel
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 16066292677
noncomputable def c2835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc33f0c8ccdf334cf2f0c4f3cfcf0c3c00c3c300cf00f1
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2835t⟩
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835t.values = true := by
  decide +kernel
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 17346292677
noncomputable def c2836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f33cbccdf0cbcf203c4f3cfcf0c3c00c3c300cf0ccd
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2836t⟩
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836t.values = true := by
  decide +kernel
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 18626292677
noncomputable def c2837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f33cbccdf0cbcf203c4f3cfcf0c3c00c3c300cf0ccd
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2837t⟩
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837t.values = true := by
  decide +kernel
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 22466292677
noncomputable def c2838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f33cbccdf0cbcf203c4f3cfcf0c3c00c3c300cf0ccd
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2838t⟩
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838t.values = true := by
  decide +kernel
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 709508677
noncomputable def c2839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c7c3c33f3cfc03c30f000c3030f0c0c3c
noncomputable def c2839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0ef0cfc0e0c38f0e3337ccd0fc4ff1ffc7c32
noncomputable def c2839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2839tl c2839tr
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2839t⟩
theorem c2839tl_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tl.values = true := by
  decide +kernel
theorem c2839tr_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tr.values = true := by
  decide +kernel
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2839tl c2839tr (by decide +kernel) c2839tl_closed c2839tr_closed
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 712708677
noncomputable def c2840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0ef0cf30ef0c830e3c3b0f13334c3c00c3c3003c7ccd
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2840t⟩
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840t.values = true := by
  decide +kernel
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 719108677
noncomputable def c2841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3f0cc0f33c3830ecc3bf0ef3370f13334c3c00c3c3003c7c32
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2841t⟩
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841t.values = true := by
  decide +kernel
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 725508677
noncomputable def c2842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc334fc3cff0f000f1fc0f00c3c000c3f0300c0f03c3c
noncomputable def c2842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cff30efc0ccf0f3fccc8330efc0c833323ccc8f30e
noncomputable def c2842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2842tl c2842tr
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2842t⟩
theorem c2842tl_closed : every (GhostNGram.checkLocal c2842M c2842S 2) c2842tl.values = true := by
  decide +kernel
theorem c2842tr_closed : every (GhostNGram.checkLocal c2842M c2842S 2) c2842tr.values = true := by
  decide +kernel
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 2) c2842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2842tl c2842tr (by decide +kernel) c2842tl_closed c2842tr_closed
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 731908677
noncomputable def c2843tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf2ac7174003e255c5d000f18c717400000032812ace000f094003d631c5d01ef2ac638007bc6318e001ef58c6380002800058c00000000601674800018001ee3c4aac007be2558e0
noncomputable def c2843tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf58e2f2c003cab8bcb000f8932eec0028f1262e2ace000120c003c638bcb000158e2478055807891e000118e2478000571238200012638e08000471238200018931c580004ab891e
noncomputable def c2843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232386) c2843tl c2843tr
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x957158e231c0078c4aa3c4a558d6318c6389300018000), (unpackWindows 5 3 5 0xab2ace001c0028000), c2843t⟩
theorem c2843tl_closed : every (GhostNGram.checkLocal c2843M c2843S 2) c2843tl.values = true := by
  decide +kernel
theorem c2843tr_closed : every (GhostNGram.checkLocal c2843M c2843S 2) c2843tr.values = true := by
  decide +kernel
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 2) c2843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232386) c2843tl c2843tr (by decide +kernel) c2843tl_closed c2843tr_closed
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 741508677
noncomputable def c2844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf337ffcf0f3cfc03c4ff0ffc0cf000c3c30f3c0c3c
noncomputable def c2844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfffefcfbcfef0cfc3e0cfbc323f37fcd0cc8f3e
noncomputable def c2844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2844tl c2844tr
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2844t⟩
theorem c2844tl_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tl.values = true := by
  decide +kernel
theorem c2844tr_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tr.values = true := by
  decide +kernel
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2844tl c2844tr (by decide +kernel) c2844tl_closed c2844tr_closed
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 744708677
noncomputable def c2845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfbc330cfbccdf0c8f3ef3c40f133c4c3c00c3c30f0f0ccd
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2845t⟩
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845t.values = true := by
  decide +kernel
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 751108677
noncomputable def c2846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcf833e3cfbc33f3340f13334c3c00c3c30f0f3c32
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2846t⟩
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  decide +kernel
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 757508677
noncomputable def c2847t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0333ccfbf33e3c0c8f0cdfc334333eff3f03cfc3f3f0303c000c3f030033f000f1
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2847t⟩
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 2) c2847t.values = true := by
  decide +kernel
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 3266316677
noncomputable def c2848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30ff0cbc33cc3f0f13334c3c00c3c3003c7ccd
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2848t⟩
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848t.values = true := by
  decide +kernel
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 4546316677
noncomputable def c2849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccdc0c80f100c3c3030f30f1
noncomputable def c2849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3cc0fc3c8c33f0cc30f
noncomputable def c2849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2849tl c2849tr
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2849t⟩
theorem c2849tl_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849tl.values = true := by
  decide +kernel
theorem c2849tr_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849tr.values = true := by
  decide +kernel
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2849tl c2849tr (by decide +kernel) c2849tl_closed c2849tr_closed
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 5826316677
noncomputable def c2850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0fc3cfc3303cc30ff3370f13334c3c00c3c3003c7c32
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2850t⟩
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850t.values = true := by
  decide +kernel
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 8386316677
noncomputable def c2851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc334fc3cff0f000f1fc0f00c3c000c3f0300c0f03c3c
noncomputable def c2851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3ff0f30cc3cf30ffcccbf033fc0c833323ccc8f0f3
noncomputable def c2851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2851tl c2851tr
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2851t⟩
theorem c2851tl_closed : every (GhostNGram.checkLocal c2851M c2851S 2) c2851tl.values = true := by
  decide +kernel
theorem c2851tr_closed : every (GhostNGram.checkLocal c2851M c2851S 2) c2851tr.values = true := by
  decide +kernel
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 2) c2851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2851tl c2851tr (by decide +kernel) c2851tl_closed c2851tr_closed
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 16066316677
noncomputable def c2852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0cfccdf0c833ff3c40f133c4c3c00c3c30f0f0ccd
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2852t⟩
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  decide +kernel
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 17346316677
noncomputable def c2853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffcf2f0cc33ff0c8ccdf334c3c00c3c3003c4cf2
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2853t⟩
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853t.values = true := by
  decide +kernel
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 18626316677
noncomputable def c2854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff3cfc3333cc33ff3340f13334c3c00c3c30f0f3c32
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2854t⟩
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854t.values = true := by
  decide +kernel
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 22466316677
noncomputable def c2855tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33343ccd3c33400f1033c7f0cd0c0f033f00ffc030f0000c3f0300f3c0333c
noncomputable def c2855tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33f00cfc0f33fc0fc333ffc0ccf0f23f3c80fcdff33403cd3c0c80333
noncomputable def c2855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2855tl c2855tr
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2855t⟩
theorem c2855tl_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855tl.values = true := by
  decide +kernel
theorem c2855tr_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855tr.values = true := by
  decide +kernel
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2855tl c2855tr (by decide +kernel) c2855tl_closed c2855tr_closed
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 709572677
noncomputable def c2856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff33fc3ff0c3c00c3c30c0f03fc
noncomputable def c2856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccccef338c32c3c4cfdf3f7c32
noncomputable def c2856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2856tl c2856tr
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2856t⟩
theorem c2856tl_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856tl.values = true := by
  decide +kernel
theorem c2856tr_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856tr.values = true := by
  decide +kernel
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2856tl c2856tr (by decide +kernel) c2856tl_closed c2856tr_closed
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
noncomputable def c2857M : Machine 4 := unpackMachine4 712772677
noncomputable def c2857tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c0c30f0c3cf0
noncomputable def c2857tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff303103c73fc33f3cfc0ff0ffc
noncomputable def c2857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c2857tll c2857tlr
noncomputable def c2857trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f703dcfc4ff1ffc40fd
noncomputable def c2857trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f338fceff3bc0e3ff7ffdf0c8cce
noncomputable def c2857tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2857trl c2857trr
noncomputable def c2857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2857tl c2857tr
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2857t⟩
theorem c2857tll_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tll.values = true := by
  decide +kernel
theorem c2857tlr_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tlr.values = true := by
  decide +kernel
theorem c2857tl_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c2857tll c2857tlr (by decide +kernel) c2857tll_closed c2857tlr_closed
theorem c2857trl_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857trl.values = true := by
  decide +kernel
theorem c2857trr_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857trr.values = true := by
  decide +kernel
theorem c2857tr_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2857trl c2857trr (by decide +kernel) c2857trl_closed c2857trr_closed
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2857tl c2857tr (by decide +kernel) c2857tl_closed c2857tr_closed
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 715972677
noncomputable def c2858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13ff3ffc03c43fc00c3c3030f33fc
noncomputable def c2858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcce30cf00ef3f4032f0c8cce
noncomputable def c2858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2858tl c2858tr
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2858t⟩
theorem c2858tl_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tl.values = true := by
  decide +kernel
theorem c2858tr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tr.values = true := by
  decide +kernel
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2858tl c2858tr (by decide +kernel) c2858tl_closed c2858tr_closed
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 728772677
noncomputable def c2859tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x49e32812ace000ee940558077a9c000a393dab00000003281000a0001630002ca4f58c0000000060167480001800001293c6000004a4f894
noncomputable def c2859tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaba800395e2ace000120c0088e5293e0157294a4f8008ca5293e01560000e08056807293e000a3949ed40004a527c5015601c9f540558e5293e
noncomputable def c2859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749021101) c2859tl c2859tr
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x25290e5200e5293c0018000), (unpackWindows 4 3 5 0x156559c0028000), c2859t⟩
theorem c2859tl_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859tl.values = true := by
  decide +kernel
theorem c2859tr_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859tr.values = true := by
  decide +kernel
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749021101) c2859tl c2859tr (by decide +kernel) c2859tl_closed c2859tr_closed
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 731972677
noncomputable def c2860tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3d6b5cdd000f0657374003b2b5cdd0000000ca0407bb2b5ac001ef5ad6b00ab38003ca501ee3832ac000032b999c00015ae6670002800058c000000006016748000180015601e667007bc195ac0
noncomputable def c2860tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3c18cbbb000ecac2ecc003d6b0bb300275ad6198009c1958660026cad6198ab3800048300015ac1938055807064e0000cac1938000418c71600015830e08000318e382000a38318b8ab98003866
noncomputable def c2860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232386) c2860tl c2860tr
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b5ab2b5832b5ac195800701c1906300018000), (unpackWindows 5 3 5 0xab2ace001c0028000), c2860t⟩
theorem c2860tl_closed : every (GhostNGram.checkLocal c2860M c2860S 2) c2860tl.values = true := by
  decide +kernel
theorem c2860tr_closed : every (GhostNGram.checkLocal c2860M c2860S 2) c2860tr.values = true := by
  decide +kernel
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 2) c2860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232386) c2860tl c2860tr (by decide +kernel) c2860tl_closed c2860tr_closed
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 741572677
noncomputable def c2861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0c8cfdf3f4cfefff03fc3ff0c3c00c3c30f0f00f1
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2861t⟩
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861t.values = true := by
  decide +kernel
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 744772677
noncomputable def c2862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c3030f3cfc
noncomputable def c2862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc32f0f4cfdf3f7c3e
noncomputable def c2862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2862tl c2862tr
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2862t⟩
theorem c2862tl_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tl.values = true := by
  decide +kernel
theorem c2862tr_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tr.values = true := by
  decide +kernel
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2862tl c2862tr (by decide +kernel) c2862tl_closed c2862tr_closed
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 747972677
noncomputable def c2863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0fbcfdf0c8cfe03c4ffcfff0c3c00c3c300ff0cfd
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2863t⟩
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863t.values = true := by
  decide +kernel
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 757572677
noncomputable def c2864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cfc3233f7cfd33f8ffcfff0c3c00c3c300ff00f1
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2864t⟩
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  decide +kernel
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 760772677
noncomputable def c2865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f130f0cfc00c3c300fc03fc
noncomputable def c2865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfe3ffbffef0cbc3e0ff4ffdfff4cfe
noncomputable def c2865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2865tl c2865tr
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2865t⟩
theorem c2865tl_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tl.values = true := by
  decide +kernel
theorem c2865tr_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tr.values = true := by
  decide +kernel
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2865tl c2865tr (by decide +kernel) c2865tl_closed c2865tr_closed
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 709580677
noncomputable def c2866tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3c3cc3f303c00c3030f0c0c3c
noncomputable def c2866tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c40f1cff0ffcfff30f1
noncomputable def c2866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2866tll c2866tlr
noncomputable def c2866trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd3fc7ff133f43fd
noncomputable def c2866trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38ccef0c8c0ef03bcce
noncomputable def c2866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2866trl c2866trr
noncomputable def c2866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2866tl c2866tr
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2866t⟩
theorem c2866tll_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tll.values = true := by
  decide +kernel
theorem c2866tlr_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tlr.values = true := by
  decide +kernel
theorem c2866tl_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2866tll c2866tlr (by decide +kernel) c2866tll_closed c2866tlr_closed
theorem c2866trl_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866trl.values = true := by
  decide +kernel
theorem c2866trr_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866trr.values = true := by
  decide +kernel
theorem c2866tr_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2866trl c2866trr (by decide +kernel) c2866trl_closed c2866trr_closed
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2866tl c2866tr (by decide +kernel) c2866tl_closed c2866tr_closed
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 712780677
noncomputable def c2867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc7cf10fc70f1c0c40f133c4ffc33f3cfc30f003030c3c30f0f3ffc
noncomputable def c2867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f33bfcef0c8ffdfff7c0e0ff4cfdf3f40fdffc703dc3f73fd
noncomputable def c2867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2867tl c2867tr
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2867t⟩
theorem c2867tl_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tl.values = true := by
  decide +kernel
theorem c2867tr_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tr.values = true := by
  decide +kernel
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2867tl c2867tr (by decide +kernel) c2867tl_closed c2867tr_closed
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 715980677
noncomputable def c2868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f4ff10fc73f1ffc40f13ff3ffc33f0030f0c0c3cf3f30f1
noncomputable def c2868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cffce30cc3cec33bccecf3bc0e003b00ec0c8ffdfff4032f0c80ce
noncomputable def c2868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2868tl c2868tr
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2868t⟩
theorem c2868tl_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tl.values = true := by
  decide +kernel
theorem c2868tr_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tr.values = true := by
  decide +kernel
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2868tl c2868tr (by decide +kernel) c2868tl_closed c2868tr_closed
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 728780677
noncomputable def c2869tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15935e540005ead795000126bca0400055af28100012935e54002d64d8bc000b7ab62f0002800058c000000006016748000180000b29362f00000003281
noncomputable def c2869tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x588ef59362ace000120c058ca529360163594a4d8058deb2936000b5949b14002deb26c52ace000ee940028ef56ad000b2949b140558000382
noncomputable def c2869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951721629) c2869tl c2869tr
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3b8ef5bd65594a5295eadac9b29340018000), (unpackWindows 4 3 5 0x156559c0028000), c2869t⟩
theorem c2869tl_closed : every (GhostNGram.checkLocal c2869M c2869S 2) c2869tl.values = true := by
  decide +kernel
theorem c2869tr_closed : every (GhostNGram.checkLocal c2869M c2869S 2) c2869tr.values = true := by
  decide +kernel
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 2) c2869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951721629) c2869tl c2869tr (by decide +kernel) c2869tl_closed c2869tr_closed
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 731980677
noncomputable def c2870tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16dff274ab38003fa50001fcb625400065b12810001bfe4a04055807fc9d000b6dfeb9007edb76db8000bfcb6b10002800058c00000000601674800018001fbfcdb6e00000003281
noncomputable def c2870tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf9b3bb2c003eeceecb016bbb6edf8002db76756016b9b6edf8ab38000483016a3fe6cd800066ce9160001bb3a4580558000382000f9b6ffd4003eedbff500016748e08002ff36756
noncomputable def c2870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 687838893) c2870tl c2870tr
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb6fe01ff76de6db1ff36ddbf9b6ececd9dfcb40018000), (unpackWindows 5 3 5 0xab2ace001c0028000), c2870t⟩
theorem c2870tl_closed : every (GhostNGram.checkLocal c2870M c2870S 2) c2870tl.values = true := by
  decide +kernel
theorem c2870tr_closed : every (GhostNGram.checkLocal c2870M c2870S 2) c2870tr.values = true := by
  decide +kernel
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 2) c2870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 687838893) c2870tl c2870tr (by decide +kernel) c2870tl_closed c2870tr_closed
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 741580677
noncomputable def c2871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c2871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0fbcfefffbffdf3f43fd3ff7c32
noncomputable def c2871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2871tl c2871tr
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2871t⟩
theorem c2871tl_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tl.values = true := by
  decide +kernel
theorem c2871tr_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tr.values = true := by
  decide +kernel
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2871tl c2871tr (by decide +kernel) c2871tl_closed c2871tr_closed
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 744780677
noncomputable def c2872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f10fc4cfc00c3c3030f0ffc
noncomputable def c2872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0fbcfefffbffdf3f43fd3ff7c32
noncomputable def c2872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2872tl c2872tr
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2872t⟩
theorem c2872tl_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tl.values = true := by
  decide +kernel
theorem c2872tr_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tr.values = true := by
  decide +kernel
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2872tl c2872tr (by decide +kernel) c2872tl_closed c2872tr_closed
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 747980677
noncomputable def c2873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc4cfc00c3c3030f0ffc
noncomputable def c2873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfefffbc320ff4ffdfff7c3e
noncomputable def c2873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2873tl c2873tr
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2873t⟩
theorem c2873tl_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tl.values = true := by
  decide +kernel
theorem c2873tr_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tr.values = true := by
  decide +kernel
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2873tl c2873tr (by decide +kernel) c2873tl_closed c2873tr_closed
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 757580677
noncomputable def c2874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c3030f3cfc
noncomputable def c2874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0fbcfefffbffdf3f43fd3ff7c32
noncomputable def c2874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2874tl c2874tr
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2874t⟩
theorem c2874tl_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tl.values = true := by
  decide +kernel
theorem c2874tr_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tr.values = true := by
  decide +kernel
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2874tl c2874tr (by decide +kernel) c2874tl_closed c2874tr_closed
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 760780677
noncomputable def c2875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc4cfc00c3c3030f0ffc
noncomputable def c2875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfefffbc320ff4ffdfff7c3e
noncomputable def c2875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2875tl c2875tr
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2875t⟩
theorem c2875tl_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tl.values = true := by
  decide +kernel
theorem c2875tr_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tr.values = true := by
  decide +kernel
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2875tl c2875tr (by decide +kernel) c2875tl_closed c2875tr_closed
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 709588677
noncomputable def c2876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c70fc03c70f130f3c3c00c3030f0c00fc
noncomputable def c2876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cf38fceff38c0e33f7cfdf0c83ce
noncomputable def c2876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2876tl c2876tr
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2876t⟩
theorem c2876tl_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tl.values = true := by
  decide +kernel
theorem c2876tr_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tr.values = true := by
  decide +kernel
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2876tl c2876tr (by decide +kernel) c2876tl_closed c2876tr_closed
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 715988677
noncomputable def c2877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd00c80f100c3c3030f30f1
noncomputable def c2877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffce30cf3ce033b0ce0f38fce
noncomputable def c2877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2877tl c2877tr
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2877t⟩
theorem c2877tl_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877tl.values = true := by
  decide +kernel
theorem c2877tr_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877tr.values = true := by
  decide +kernel
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2877tl c2877tr (by decide +kernel) c2877tl_closed c2877tr_closed
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 731988677
noncomputable def c2878tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f3463afc007cee979ec01f2e63afc007c8f74bb8000000006016748000180000a000163007cb1d79ec
noncomputable def c2878tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ba3a0580005f743820000ee50e0805580003822ace000f694003b1d7de5000fba5f79400051d0382
noncomputable def c2878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2878tll c2878tlr
noncomputable def c2878tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xec77334c003bafbcd3000f4bef34cab38000483000ee63b998003d18ee66000fba3b30cf99d18e65e01f3ba31d38f99b98e65e000a3dd1cb80003afba1e00014bee87800031dca1e01f2c731d38f998f7465e
noncomputable def c2878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951737886) c2878tl c2878tr
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x18ee52fb75f601ef74bb1d71ee9ba3a8c7398edd18c7300018000), (unpackWindows 6 3 5 0x7c80ab2ace001c0028000), c2878t⟩
theorem c2878tll_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tll.values = true := by
  decide +kernel
theorem c2878tlr_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tlr.values = true := by
  decide +kernel
theorem c2878tl_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2878tll c2878tlr (by decide +kernel) c2878tll_closed c2878tlr_closed
theorem c2878tr_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tr.values = true := by
  decide +kernel
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951737886) c2878tl c2878tr (by decide +kernel) c2878tl_closed c2878tr_closed
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 741588677
noncomputable def c2879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ffbc32f0f8ffe33f7cfc03c4c3c00c3c3033f3cfd
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2879t⟩
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879t.values = true := by
  decide +kernel
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 744788677
noncomputable def c2880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cfc320ff8ffe03c4cfd00c3c3030f3cfd
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2880t⟩
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880t.values = true := by
  decide +kernel
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 747988677
noncomputable def c2881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ff8cfef3f8ffef0c8cfdf3f4c3c00c3c3003c7c3e
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2881t⟩
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  decide +kernel
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 757588677
noncomputable def c2882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffc30f0cfc00c3c300fc3cfc
noncomputable def c2882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3fe3ffbffef0f8cfe33f7cfdf0cbcfe
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2882t⟩
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tl.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tr.values = true := by
  decide +kernel
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 760788677
noncomputable def c2883tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa3bcdab4002c6316d5000116bca040004daf2812ace000ee94002ce2dabc000b79b6af0002800058c000000006016748000180000b18b6af00000003281
noncomputable def c2883tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a8ef38b62ace000120c05ac6318b6016b38c62d805ade718b6000138b5e580005e6d796000b79c5b540558000382000118b5e58055807799e
noncomputable def c2883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753080021) c2883tl c2883tr
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3b8ef3bce338c6318de6d9c5b18b40018000), (unpackWindows 4 3 5 0x156559c0028000), c2883t⟩
theorem c2883tl_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tl.values = true := by
  decide +kernel
theorem c2883tr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tr.values = true := by
  decide +kernel
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753080021) c2883tl c2883tr (by decide +kernel) c2883tl_closed c2883tr_closed
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 8386396677
noncomputable def c2884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4f0fd3fcf00f3c0fcf3ff3c3ccf3f03c0ccf0303c000c3f0303c0f3f33c
noncomputable def c2884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cffc33ff00f3c33c33cffcfc833f23cfc8f0f23c0cbf032fc3cbf033
noncomputable def c2884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2884tl c2884tr
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2884t⟩
theorem c2884tl_closed : every (GhostNGram.checkLocal c2884M c2884S 2) c2884tl.values = true := by
  decide +kernel
theorem c2884tr_closed : every (GhostNGram.checkLocal c2884M c2884S 2) c2884tr.values = true := by
  decide +kernel
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 2) c2884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2884tl c2884tr (by decide +kernel) c2884tl_closed c2884tr_closed
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 16066396677
noncomputable def c2885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc32f0cc3ff03c4cfd00c3c3030f3cfd
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2885t⟩
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885t.values = true := by
  decide +kernel
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 18626396677
noncomputable def c2886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0c8cfdf3f4c3c00c3c3003c7c33
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2886t⟩
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  decide +kernel
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 821468677
noncomputable def c2887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1f0c40f13ff0cfcf3f3ffcffc03f03fc0cf000c3c30f3c0c3c
noncomputable def c2887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ffb0fef3fb3fef0fbc32c0f8fcdf3343cdff340fe
noncomputable def c2887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2887tl c2887tr
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2887t⟩
theorem c2887tl_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tl.values = true := by
  decide +kernel
theorem c2887tr_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tr.values = true := by
  decide +kernel
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2887tl c2887tr (by decide +kernel) c2887tl_closed c2887tr_closed
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 2050292677
noncomputable def c2888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310cf0f3cfcf0c3c00c3030f0c3c3c
noncomputable def c2888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cbcf2f0cfccd33c7cf13337c32
noncomputable def c2888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2888tl c2888tr
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2888t⟩
theorem c2888tl_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888tl.values = true := by
  decide +kernel
theorem c2888tr_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888tr.values = true := by
  decide +kernel
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2888tl c2888tr (by decide +kernel) c2888tl_closed c2888tr_closed
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 3330292677
noncomputable def c2889tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33c0c0f3303c00cf0f330000c33030fc0c3f330
noncomputable def c2889tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cd003c7c0f1f33c7c031cccf0f33cfccf3f031
noncomputable def c2889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c2889tll c2889tlr
noncomputable def c2889trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f23c0c830f2cc3c8fccdfc3343ccdcf337fccd
noncomputable def c2889trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30f3c03ff00f3cc3ffcf20f3cb3cf23f3cbf033
noncomputable def c2889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2889trl c2889trr
noncomputable def c2889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2889tl c2889tr
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2889t⟩
theorem c2889tll_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tll.values = true := by
  decide +kernel
theorem c2889tlr_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tlr.values = true := by
  decide +kernel
theorem c2889tl_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c2889tll c2889tlr (by decide +kernel) c2889tll_closed c2889tlr_closed
theorem c2889trl_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889trl.values = true := by
  decide +kernel
theorem c2889trr_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889trr.values = true := by
  decide +kernel
theorem c2889tr_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2889trl c2889trr (by decide +kernel) c2889trl_closed c2889trr_closed
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2889tl c2889tr (by decide +kernel) c2889tl_closed c2889tr_closed
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 4610292677
noncomputable def c2890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3cf0c433c00c3c3030f333c
noncomputable def c2890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3c8c33f0cfc323337ccdc0c8cf2
noncomputable def c2890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2890tl c2890tr
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2890t⟩
theorem c2890tl_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890tl.values = true := by
  decide +kernel
theorem c2890tr_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890tr.values = true := by
  decide +kernel
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2890tl c2890tr (by decide +kernel) c2890tl_closed c2890tr_closed
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 5890292677
noncomputable def c2891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313cf3f3c30c433c00c3c3030f333c
noncomputable def c2891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3cb033f0cfc32c3c4ccdf334cf2
noncomputable def c2891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2891tl c2891tr
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2891t⟩
theorem c2891tl_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tl.values = true := by
  decide +kernel
theorem c2891tr_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tr.values = true := by
  decide +kernel
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2891tl c2891tr (by decide +kernel) c2891tl_closed c2891tr_closed
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 8450292677
noncomputable def c2892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcf2f0cfc323337ccd33cbc313cf3f3cf0f0030f0c0c3c0cf00f1
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2892t⟩
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  decide +kernel
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 9730292677
noncomputable def c2893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3cfcf3c3130f3c3c00c3c3000f033c
noncomputable def c2893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cbcf2f0ccc32f034ccdf337c32
noncomputable def c2893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2893tl c2893tr
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2893t⟩
theorem c2893tl_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tl.values = true := by
  decide +kernel
theorem c2893tr_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tr.values = true := by
  decide +kernel
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2893tl c2893tr (by decide +kernel) c2893tl_closed c2893tr_closed
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 12290292677
noncomputable def c2894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fcf0c31f0c433c00c3c3030f0f3c
noncomputable def c2894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cc00f303fcf2f337c3233c8033
noncomputable def c2894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2894tl c2894tr
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2894t⟩
theorem c2894tl_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894tl.values = true := by
  decide +kernel
theorem c2894tr_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894tr.values = true := by
  decide +kernel
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2894tl c2894tr (by decide +kernel) c2894tl_closed c2894tr_closed
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 14850292677
noncomputable def c2895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc33f0c8ccdf334cf2f0c4f3cfcf0c3c00c3c300cf00f1
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2895t⟩
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  decide +kernel
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 16130292677
noncomputable def c2896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc33f0c8ccdf334cf2f0c4f3cfcf0c3c00c3c300cf00f1
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2896t⟩
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  decide +kernel
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 17410292677
noncomputable def c2897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc33f0c8ccdf334cf2f0c4f3cfcf0c3c00c3c300cf00f1
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2897t⟩
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  decide +kernel
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 18690292677
noncomputable def c2898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc33f0c8ccdf334cf2f0c4f3cfcf0c3c00c3c300cf00f1
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2898t⟩
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  decide +kernel
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 22530292677
noncomputable def c2899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc33f0c8ccdf334cf2f0c4f3cfcf0c3c00c3c300cf00f1
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2899t⟩
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  decide +kernel
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 25090292677
noncomputable def c2900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37c3203c4ccdf334f3cfcf0c3c00c3c300cf3c31
noncomputable def c2900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f3f3c8ff2ffcbc3f
noncomputable def c2900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2900tl c2900tr
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2900t⟩
theorem c2900tl_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tl.values = true := by
  decide +kernel
theorem c2900tr_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tr.values = true := by
  decide +kernel
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2900tl c2900tr (by decide +kernel) c2900tl_closed c2900tr_closed
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 773508677
noncomputable def c2901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf133f3cfcf0c70f030f3c3000c303003c3c3c
noncomputable def c2901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0ef0cfc0e0c38f0e3337ccd0fc4ff1ffc7c32
noncomputable def c2901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2901tl c2901tr
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2901t⟩
theorem c2901tl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tl.values = true := by
  decide +kernel
theorem c2901tr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tr.values = true := by
  decide +kernel
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2901tl c2901tr (by decide +kernel) c2901tl_closed c2901tr_closed
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 776708677
noncomputable def c2902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc3bc33cc3bc320c38f0e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2902t⟩
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902t.values = true := by
  decide +kernel
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 783108677
noncomputable def c2903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f13034ccd30c7c3100c3c3030f00f1
noncomputable def c2903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033f0cc0f3cc38f0e003b00e0c3bf0e
noncomputable def c2903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2903tl c2903tr
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2903t⟩
theorem c2903tl_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tl.values = true := by
  decide +kernel
theorem c2903tr_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tr.values = true := by
  decide +kernel
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2903tl c2903tr (by decide +kernel) c2903tl_closed c2903tr_closed
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 789508677
noncomputable def c2904tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00d3c337f0313f0f3fc3c003c7f03c030f0303c000c3f0303c0f03c3c
noncomputable def c2904tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc3cff30e0cc38f30efc0cff3323c03833323c0cbf0323cccbf00e
noncomputable def c2904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2904tl c2904tr
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2904t⟩
theorem c2904tl_closed : every (GhostNGram.checkLocal c2904M c2904S 2) c2904tl.values = true := by
  decide +kernel
theorem c2904tr_closed : every (GhostNGram.checkLocal c2904M c2904S 2) c2904tr.values = true := by
  decide +kernel
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 2) c2904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2904tl c2904tr (by decide +kernel) c2904tl_closed c2904tr_closed
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 792708677
noncomputable def c2905tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf3bbb118b83cee38c62e0f3bc6318b83cef88c62e0f3b80038b800000000600e928000180000a0001630f3b80718b8
noncomputable def c2905tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x79807175d0156376287400045d8a1d01e6ec52ec567480037153cef176234167480002810000000ca04000628c715
noncomputable def c2905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046778579152) c2905tll c2905tlr
noncomputable def c2905trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x518e38201e718baf84079e22ebe101560000e08079806ebe101e718c5d74079e23175d01e6ec45d740798e2ebe1
noncomputable def c2905trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3c5d89d32ace000120c003e28c9bb000e376274c003c62ec4e2ace01bb098002bb1462e000e38bb138003e22ec4e
noncomputable def c2905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61948802) c2905trl c2905trr
noncomputable def c2905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32629790557) c2905tl c2905tr
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x117606ec3b14762388c63188e3100e388ba3170e2e00dd8a300018000), (unpackWindows 7 3 5 0x3cc055ace92ace001c0028000), c2905t⟩
theorem c2905tll_closed : every (GhostNGram.checkLocal c2905M c2905S 2) c2905tll.values = true := by
  decide +kernel
theorem c2905tlr_closed : every (GhostNGram.checkLocal c2905M c2905S 2) c2905tlr.values = true := by
  decide +kernel
theorem c2905tl_closed : every (GhostNGram.checkLocal c2905M c2905S 2) c2905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046778579152) c2905tll c2905tlr (by decide +kernel) c2905tll_closed c2905tlr_closed
theorem c2905trl_closed : every (GhostNGram.checkLocal c2905M c2905S 2) c2905trl.values = true := by
  decide +kernel
theorem c2905trr_closed : every (GhostNGram.checkLocal c2905M c2905S 2) c2905trr.values = true := by
  decide +kernel
theorem c2905tr_closed : every (GhostNGram.checkLocal c2905M c2905S 2) c2905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61948802) c2905trl c2905trr (by decide +kernel) c2905trl_closed c2905trr_closed
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 2) c2905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32629790557) c2905tl c2905tr (by decide +kernel) c2905tl_closed c2905tr_closed
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 795908677
noncomputable def c2906tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfbcbb979b83ef23772f40fbcce739b83ef379ce6e0fbcf2f39b83ef2000e6e0fbc80739b800000000600e928000180000a0001630fbc8e739b8
noncomputable def c2906tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7df2f376501f6ee5dd9407d8e7376501f739cdd9407dde7376559d2000dc5407dbb94cb13ef37772f4167480002810000000ca0407d8073765
noncomputable def c2906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1081473878992) c2906tll c2906tlr
noncomputable def c2906trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4ddca1e000177728780003b943820001ca320580558ddca1e01f7cbbb3c4055800038201f639bb3c407dce6ecf101f779bb3c40005190382
noncomputable def c2906trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf777374c003f28cdc3000e377374c003cddcdd3000f79bb9b8003f2eee6e000aee518b80038e6ee6e000f39bb9b8ab38000483
noncomputable def c2906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735379385894) c2906trl c2906trr
noncomputable def c2906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33689103601) c2906tl c2906tr
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x2eee4ddc1bb8ee5ddca72f3bce739cc7398073e5dd79ba7370e6e00ddca300018000), (unpackWindows 7 3 5 0x3ec055ace92ace001c0028000), c2906t⟩
theorem c2906tll_closed : every (GhostNGram.checkLocal c2906M c2906S 2) c2906tll.values = true := by
  decide +kernel
theorem c2906tlr_closed : every (GhostNGram.checkLocal c2906M c2906S 2) c2906tlr.values = true := by
  decide +kernel
theorem c2906tl_closed : every (GhostNGram.checkLocal c2906M c2906S 2) c2906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1081473878992) c2906tll c2906tlr (by decide +kernel) c2906tll_closed c2906tlr_closed
theorem c2906trl_closed : every (GhostNGram.checkLocal c2906M c2906S 2) c2906trl.values = true := by
  decide +kernel
theorem c2906trr_closed : every (GhostNGram.checkLocal c2906M c2906S 2) c2906trr.values = true := by
  decide +kernel
theorem c2906tr_closed : every (GhostNGram.checkLocal c2906M c2906S 2) c2906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735379385894) c2906trl c2906trr (by decide +kernel) c2906trl_closed c2906trr_closed
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 2) c2906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33689103601) c2906tl c2906tr (by decide +kernel) c2906tl_closed c2906tr_closed
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 805508677
noncomputable def c2907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf0c40f1f034ff0ffc0cf000c3c30f3c0c3c
noncomputable def c2907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff33cfbf3ef0ccc3ef0fbc323f37fcd0cc833e
noncomputable def c2907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2907tl c2907tr
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2907t⟩
theorem c2907tl_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tl.values = true := by
  decide +kernel
theorem c2907tr_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tr.values = true := by
  decide +kernel
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2907tl c2907tr (by decide +kernel) c2907tl_closed c2907tr_closed
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 808708677
noncomputable def c2908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333cfbf3ef0c8ccdf33433e33c7c3103c4c3c00c3c30f0f3cf1
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2908t⟩
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  decide +kernel
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 815108677
noncomputable def c2909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0d3337c3100c3c3030f00f1
noncomputable def c2909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c2909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2909tl c2909tr
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2909t⟩
theorem c2909tl_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909tl.values = true := by
  decide +kernel
theorem c2909tr_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909tr.values = true := by
  decide +kernel
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2909tl c2909tr (by decide +kernel) c2909tl_closed c2909tr_closed
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 821508677
noncomputable def c2910t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0ccf33efccf8f0323c337f0cd0ccfbf0313f3f3fcfc033f00030fc0c0303c0f3f000f1
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2910t⟩
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 2) c2910t.values = true := by
  decide +kernel
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 824708677
noncomputable def c2911tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x78de54a5d01e32a52974000529791d0156375e4740004a9791d01e2ebca8d4000000328159d2000dc54002800058c00000000600e92800018059d20000a040005e4d715
noncomputable def c2911tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf2a5e32c003d2978cb000f4a52f18ab38000483000f79362ec002baf26ae000f7952f1800052f238201560000e0800049ae3822ace01bae98003ca94bc6
noncomputable def c2911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32433064541) c2911tl c2911tr
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14a5e54b8dd7a5292a52f2a3af200dd79340018000), (unpackWindows 6 3 5 0x55ace92ace001c0028000), c2911t⟩
theorem c2911tl_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911tl.values = true := by
  decide +kernel
theorem c2911tr_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911tr.values = true := by
  decide +kernel
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32433064541) c2911tl c2911tr (by decide +kernel) c2911tl_closed c2911tr_closed
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 3330316677
noncomputable def c2912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3fc32f0cf30f33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2912t⟩
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  decide +kernel
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 4610316677
noncomputable def c2913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c4ccdf337c3100c3c3030f00f1
noncomputable def c2913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3fc3303cb0f230ccc0f
noncomputable def c2913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2913tl c2913tr
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2913t⟩
theorem c2913tl_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tl.values = true := by
  decide +kernel
theorem c2913tr_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tr.values = true := by
  decide +kernel
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2913tl c2913tr (by decide +kernel) c2913tl_closed c2913tr_closed
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 5890316677
noncomputable def c2914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f13034ccd30c7c3100c3c3030f00f1
noncomputable def c2914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fc3cc00f00cfc3303cf00f
noncomputable def c2914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2914tl c2914tr
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2914t⟩
theorem c2914tl_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tl.values = true := by
  decide +kernel
theorem c2914tr_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tr.values = true := by
  decide +kernel
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2914tl c2914tr (by decide +kernel) c2914tl_closed c2914tr_closed
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 8450316677
noncomputable def c2915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00d3c337f0313f0f3fc3c003c7f03c030f0303c000c3f0303c0f03c3c
noncomputable def c2915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3ff00ffc3ccf00f0cc3ff332fc0cc33323c0cbf0323ccc8f0f3
noncomputable def c2915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2915tl c2915tr
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2915t⟩
theorem c2915tl_closed : every (GhostNGram.checkLocal c2915M c2915S 2) c2915tl.values = true := by
  decide +kernel
theorem c2915tr_closed : every (GhostNGram.checkLocal c2915M c2915S 2) c2915tr.values = true := by
  decide +kernel
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 2) c2915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2915tl c2915tr (by decide +kernel) c2915tl_closed c2915tr_closed
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
