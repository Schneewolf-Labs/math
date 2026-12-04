import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c2928M : Machine 4 := unpackMachine4 12387367597
noncomputable def c2928tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc0c0f0333c0c330000c0c030330c0cf30
noncomputable def c2928tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcf3f33c3fcf3fc3c3c0f3f03c3f0f0f33c
noncomputable def c2928tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c2928tlll c2928tllr
noncomputable def c2928tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c400f10c3c43ffcfcff0cffcffff0c3fc0f3f3fcfc033f0c0fc0c3f3f0fc333f033fc
noncomputable def c2928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c2928tll c2928tlr
noncomputable def c2928trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0803c20cf0833020ffc430020f0083f02
noncomputable def c2928trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0ffe3fff803fe3c3f83cfe3f3f8f3fe
noncomputable def c2928trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c2928trll c2928trlr
noncomputable def c2928trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cf3cf03f3cfccf3c33c3ccf00f3c3f0f00c3c330f0ffcc0f3300fcc33f30303c30cf
noncomputable def c2928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c2928trl c2928trr
noncomputable def c2928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c2928tl c2928tr
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2928t⟩
theorem c2928tlll_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tlll.values = true := by
  decide +kernel
theorem c2928tllr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tllr.values = true := by
  decide +kernel
theorem c2928tll_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c2928tlll c2928tllr (by decide +kernel) c2928tlll_closed c2928tllr_closed
theorem c2928tlr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tlr.values = true := by
  decide +kernel
theorem c2928tl_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c2928tll c2928tlr (by decide +kernel) c2928tll_closed c2928tlr_closed
theorem c2928trll_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928trll.values = true := by
  decide +kernel
theorem c2928trlr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928trlr.values = true := by
  decide +kernel
theorem c2928trl_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c2928trll c2928trlr (by decide +kernel) c2928trll_closed c2928trlr_closed
theorem c2928trr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928trr.values = true := by
  decide +kernel
theorem c2928tr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c2928trl c2928trr (by decide +kernel) c2928trl_closed c2928trr_closed
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c2928tl c2928tr (by decide +kernel) c2928tl_closed c2928tr_closed
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 14947367597
noncomputable def c2929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccfe0fcc0f100c3c3c03f03c2
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2929t⟩
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  decide +kernel
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 18787367597
noncomputable def c2930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020f080f133c7cf103f0cfc00c3030f0f3cfc
noncomputable def c2930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f30ff8ffefffbc3f
noncomputable def c2930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2930tl c2930tr
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2930t⟩
theorem c2930tl_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tl.values = true := by
  decide +kernel
theorem c2930tr_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tr.values = true := by
  decide +kernel
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2930tl c2930tr (by decide +kernel) c2930tl_closed c2930tr_closed
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 21347367597
noncomputable def c2931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffe0f08cfe0fcc3fcfff00fc00c3c3cf3f00f1
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2931t⟩
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  decide +kernel
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 23907367597
noncomputable def c2932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c3c03f3cfc
noncomputable def c2932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffe0f08cfe0ff83f3
noncomputable def c2932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2932tl c2932tr
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2932t⟩
theorem c2932tl_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tl.values = true := by
  decide +kernel
theorem c2932tr_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tr.values = true := by
  decide +kernel
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2932tl c2932tr (by decide +kernel) c2932tl_closed c2932tr_closed
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 25187367597
noncomputable def c2933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcccfe3ff8cff03c43fcfff00fc00c3c3cf3f03c2
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2933t⟩
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  decide +kernel
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 8556967597
noncomputable def c2934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0f033ccfe0fcfc0f03f00f100c033030f03c2
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2934t⟩
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  decide +kernel
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 16236967597
noncomputable def c2935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe0fcc0f100c00fcf0c43c2
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2935t⟩
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  decide +kernel
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 21356967597
noncomputable def c2936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0ffc3f333f8ffef0fc3f13ff00f133f00300fc00fc0ff03c2
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2936t⟩
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  decide +kernel
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 2195367597
noncomputable def c2937tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf003cc0f033cccc30f000c30300cc33f0
noncomputable def c2937tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf1f3c43fcfcf00fcc3f33fc
noncomputable def c2937tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2937tll c2937tlr
noncomputable def c2937trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cfcf30fcffce0f083ce3f380f3
noncomputable def c2937trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3ff0f303fc0f3c3c0cf
noncomputable def c2937tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2937trl c2937trr
noncomputable def c2937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2937tl c2937tr
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2937t⟩
theorem c2937tll_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tll.values = true := by
  decide +kernel
theorem c2937tlr_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tlr.values = true := by
  decide +kernel
theorem c2937tl_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2937tll c2937tlr (by decide +kernel) c2937tll_closed c2937tlr_closed
theorem c2937trl_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937trl.values = true := by
  decide +kernel
theorem c2937trr_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937trr.values = true := by
  decide +kernel
theorem c2937tr_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2937trl c2937trr (by decide +kernel) c2937trl_closed c2937trr_closed
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2937tl c2937tr (by decide +kernel) c2937tl_closed c2937tr_closed
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 2227367597
noncomputable def c2938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f103c4ffcfff0cf10ff00fcc3f03f000c3030c0f33fc
noncomputable def c2938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fc0f333c3cf3fcfcf30fcfffe0ff8ffe33cfff3
noncomputable def c2938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2938tl c2938tr
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2938t⟩
theorem c2938tl_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tl.values = true := by
  decide +kernel
theorem c2938tr_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tr.values = true := by
  decide +kernel
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2938tl c2938tr (by decide +kernel) c2938tl_closed c2938tr_closed
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 3456175597
noncomputable def c2939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff3333f3f3ff083f33fcf3c2c0343c203c403003f30fcc3c4fc2
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2939t⟩
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939t.values = true := by
  decide +kernel
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 3456191597
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0b00d00080f100c00fcc3f30f1
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fff3333f3f33f0bfc20fccff3
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 3456215597
noncomputable def c2941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333f30d03343c203f00f100c0c300cc300d
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2941t⟩
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  decide +kernel
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 3456295597
noncomputable def c2942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333f3fdc3f43fd0f083f10ff00f13fc003033c03f003f303d
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2942t⟩
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  decide +kernel
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 4742567597
noncomputable def c2943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0b3c2c0080c2c30803103c40fc00c003cc3f30f1
noncomputable def c2943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff3ffccc0fc3cc3f3ff0b00e03cf3f3
noncomputable def c2943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2943tl c2943tr
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2943t⟩
theorem c2943tl_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tl.values = true := by
  decide +kernel
theorem c2943tr_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tr.values = true := by
  decide +kernel
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2943tl c2943tr (by decide +kernel) c2943tl_closed c2943tr_closed
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 4790567597
noncomputable def c2944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf0ffb03ec3fb3fe3fc4cf10fc43fc00c00fc03c43c2
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2944t⟩
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  decide +kernel
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 9856239597
noncomputable def c2945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c200cc30d3037c0d030803103c433c00c003c03f000d
noncomputable def c2945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3cccf303fc0f3c3fcf30fcff33f0ccf3303cc00f
noncomputable def c2945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2945tl c2945tr
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2945t⟩
theorem c2945tl_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tl.values = true := by
  decide +kernel
theorem c2945tr_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tr.values = true := by
  decide +kernel
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2945tl c2945tr (by decide +kernel) c2945tl_closed c2945tr_closed
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 14976167597
noncomputable def c2946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0f083f303f0030f0f00f1
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2946t⟩
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946t.values = true := by
  decide +kernel
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 16256191597
noncomputable def c2947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0bc0dc0080f100c00fcc3f30f1
noncomputable def c2947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffff333ff3f33f0bfc20fccff3
noncomputable def c2947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2947tl c2947tr
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2947t⟩
theorem c2947tl_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tl.values = true := by
  decide +kernel
theorem c2947tr_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tr.values = true := by
  decide +kernel
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2947tl c2947tr (by decide +kernel) c2947tl_closed c2947tr_closed
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 16256199597
noncomputable def c2948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f0343c2cf080f100c00fcc3f30f1
noncomputable def c2948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3fcfff333fc3f3c0ccc33f0cf3f3
noncomputable def c2948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2948tl c2948tr
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2948t⟩
theorem c2948tl_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tl.values = true := by
  decide +kernel
theorem c2948tr_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tr.values = true := by
  decide +kernel
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2948tl c2948tr (by decide +kernel) c2948tl_closed c2948tr_closed
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 16256255597
noncomputable def c2949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3f43c20fcc0f1f0f7c3c00c3c3003f0cfd
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2949t⟩
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  decide +kernel
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 16256279597
noncomputable def c2950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc330fcfc3d00c00fc03c43c2
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2950t⟩
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  decide +kernel
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 16256295597
noncomputable def c2951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3c23ff7ffd0fcccfd03c7c3d0ff003003f0cfc3ff3cfd
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2951t⟩
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  decide +kernel
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 16256303597
noncomputable def c2952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfffff43fd3ff43c233f43f1f0f43fc00c00fc03c7cfd
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2952t⟩
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952t.values = true := by
  decide +kernel
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 16256319597
noncomputable def c2953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0f083f303c403003f3c3d
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2953t⟩
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953t.values = true := by
  decide +kernel
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 17555367597
noncomputable def c2954tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333cc0f0c3cf0f30f0cfc033000c3030ccc003c
noncomputable def c2954tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00bf02f3c4ff1ffc73fc03c70fcfcf00fc0ff0cf1
noncomputable def c2954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2954tll c2954tlr
noncomputable def c2954trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccf30f38fceff38f0efc38c0e0f0bfc2f03bcce
noncomputable def c2954trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03fccfff3ffc3f3cffff30fccff330fff3f
noncomputable def c2954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2954trl c2954trr
noncomputable def c2954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2954tl c2954tr
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2954t⟩
theorem c2954tll_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tll.values = true := by
  decide +kernel
theorem c2954tlr_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tlr.values = true := by
  decide +kernel
theorem c2954tl_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2954tll c2954tlr (by decide +kernel) c2954tll_closed c2954tlr_closed
theorem c2954trl_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954trl.values = true := by
  decide +kernel
theorem c2954trr_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954trr.values = true := by
  decide +kernel
theorem c2954tr_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2954trl c2954trr (by decide +kernel) c2954trl_closed c2954trr_closed
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2954tl c2954tr (by decide +kernel) c2954tl_closed c2954tr_closed
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 17587367597
noncomputable def c2955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffef3f8ffe0fcfc3e03c43c20ff003003f0cfc3ff0cfe
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2955t⟩
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955t.values = true := by
  decide +kernel
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 22656239597
noncomputable def c2956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f34fcd0f080f100c00fc0ff0ccd
noncomputable def c2956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc33f0fccff3f0fff3f
noncomputable def c2956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2956tl c2956tr
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2956t⟩
theorem c2956tl_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tl.values = true := by
  decide +kernel
theorem c2956tr_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tr.values = true := by
  decide +kernel
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2956tl c2956tr (by decide +kernel) c2956tl_closed c2956tr_closed
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
