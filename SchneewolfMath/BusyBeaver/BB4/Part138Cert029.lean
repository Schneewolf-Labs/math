import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c2930M : Machine 4 := unpackMachine4 2079051217
noncomputable def c2930tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c103307c3f0f3fc000c103cc3c0f0000c3c03000cc3ccf0
noncomputable def c2930tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c3f0e0c3cc3cf33fc3403323ff04f00d3cc34330e
noncomputable def c2930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c2930tl c2930tr
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2930t⟩
theorem c2930tl_closed : every (GhostNGram.checkLocal c2930M c2930S 2) c2930tl.values = true := by
  decide +kernel
theorem c2930tr_closed : every (GhostNGram.checkLocal c2930M c2930S 2) c2930tr.values = true := by
  decide +kernel
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 2) c2930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c2930tl c2930tr (by decide +kernel) c2930tl_closed c2930tr_closed
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 3359051217
noncomputable def c2931t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc0c0f00cc8330e0ccccf0c13c0340301000c3c030003040c32
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2931t⟩
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 2) c2931t.values = true := by
  decide +kernel
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 4639051217
noncomputable def c2932t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f00cc8330e0c3ccf0c1000c3c03000304f00d
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2932t⟩
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932t.values = true := by
  decide +kernel
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 5919051217
noncomputable def c2933tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc007ccf0f0fc3cff0f0cc3cf30000c3c030f30c3c0f0
noncomputable def c2933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c10f304fcc10cf0430c10cc043f0100304f0c1
noncomputable def c2933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c2933tll c2933tlr
noncomputable def c2933trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30e00cc8000e03038f30d3ff04f00d3f034ff0d
noncomputable def c2933trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f03ccc30f30f3cc0c3303c383f0e000cc0333
noncomputable def c2933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c2933trl c2933trr
noncomputable def c2933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c2933tl c2933tr
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2933t⟩
theorem c2933tll_closed : every (GhostNGram.checkLocal c2933M c2933S 2) c2933tll.values = true := by
  decide +kernel
theorem c2933tlr_closed : every (GhostNGram.checkLocal c2933M c2933S 2) c2933tlr.values = true := by
  decide +kernel
theorem c2933tl_closed : every (GhostNGram.checkLocal c2933M c2933S 2) c2933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c2933tll c2933tlr (by decide +kernel) c2933tll_closed c2933tlr_closed
theorem c2933trl_closed : every (GhostNGram.checkLocal c2933M c2933S 2) c2933trl.values = true := by
  decide +kernel
theorem c2933trr_closed : every (GhostNGram.checkLocal c2933M c2933S 2) c2933trr.values = true := by
  decide +kernel
theorem c2933tr_closed : every (GhostNGram.checkLocal c2933M c2933S 2) c2933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c2933trl c2933trr (by decide +kernel) c2933trl_closed c2933trr_closed
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 2) c2933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c2933tl c2933tr (by decide +kernel) c2933tl_closed c2933tr_closed
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 8479051217
noncomputable def c2934tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c304fcc1f0fc3cff000307cf30f03c3cc30000c3c030f0cc3ccf0
noncomputable def c2934tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf30303c330e0fc3830f33cc34ff0d3ff04f00d3f0340332
noncomputable def c2934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c2934tl c2934tr
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2934t⟩
theorem c2934tl_closed : every (GhostNGram.checkLocal c2934M c2934S 2) c2934tl.values = true := by
  decide +kernel
theorem c2934tr_closed : every (GhostNGram.checkLocal c2934M c2934S 2) c2934tr.values = true := by
  decide +kernel
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 2) c2934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c2934tl c2934tr (by decide +kernel) c2934tl_closed c2934tr_closed
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 9759051217
noncomputable def c2935tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc3c0f0f33c3c330000c3c030f30c3cf30
noncomputable def c2935tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f30400c13c304f30100004f0013f004ff01
noncomputable def c2935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c2935tll c2935tlr
noncomputable def c2935trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038003200cc8f30d3ff04f00d3f034ff0d
noncomputable def c2935trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c3cf30003c3c330cc383f0e0c0cc30f3
noncomputable def c2935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c2935trl c2935trr
noncomputable def c2935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c2935tl c2935tr
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2935t⟩
theorem c2935tll_closed : every (GhostNGram.checkLocal c2935M c2935S 2) c2935tll.values = true := by
  decide +kernel
theorem c2935tlr_closed : every (GhostNGram.checkLocal c2935M c2935S 2) c2935tlr.values = true := by
  decide +kernel
theorem c2935tl_closed : every (GhostNGram.checkLocal c2935M c2935S 2) c2935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c2935tll c2935tlr (by decide +kernel) c2935tll_closed c2935tlr_closed
theorem c2935trl_closed : every (GhostNGram.checkLocal c2935M c2935S 2) c2935trl.values = true := by
  decide +kernel
theorem c2935trr_closed : every (GhostNGram.checkLocal c2935M c2935S 2) c2935trr.values = true := by
  decide +kernel
theorem c2935tr_closed : every (GhostNGram.checkLocal c2935M c2935S 2) c2935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c2935trl c2935trr (by decide +kernel) c2935trl_closed c2935trr_closed
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 2) c2935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c2935tl c2935tr (by decide +kernel) c2935tl_closed c2935tr_closed
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 11039051217
noncomputable def c2936tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc3c0f0f33c3c330000c3c030f30c3cf30
noncomputable def c2936tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf04f0c13f304ff013c004fc013cc0400c1
noncomputable def c2936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c2936tll c2936tlr
noncomputable def c2936tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c3cf30003c3c330fc3830330c3cc3c0e00cc8300e3fc34f00d3f034f30d000c8330e
noncomputable def c2936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c2936tl c2936tr
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2936t⟩
theorem c2936tll_closed : every (GhostNGram.checkLocal c2936M c2936S 2) c2936tll.values = true := by
  decide +kernel
theorem c2936tlr_closed : every (GhostNGram.checkLocal c2936M c2936S 2) c2936tlr.values = true := by
  decide +kernel
theorem c2936tl_closed : every (GhostNGram.checkLocal c2936M c2936S 2) c2936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c2936tll c2936tlr (by decide +kernel) c2936tll_closed c2936tlr_closed
theorem c2936tr_closed : every (GhostNGram.checkLocal c2936M c2936S 2) c2936tr.values = true := by
  decide +kernel
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 2) c2936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c2936tl c2936tr (by decide +kernel) c2936tl_closed c2936tr_closed
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 12319051217
noncomputable def c2937tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c304fcc10f007cff00c00400c1f33c3cf30f03c3cc30000c3c030f0cc3c3f0
noncomputable def c2937tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf30303c00330cc383f0e0c3ccff0d00cc8fc0d3ff04f00d3cc34000e
noncomputable def c2937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c2937tl c2937tr
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2937t⟩
theorem c2937tl_closed : every (GhostNGram.checkLocal c2937M c2937S 2) c2937tl.values = true := by
  decide +kernel
theorem c2937tr_closed : every (GhostNGram.checkLocal c2937M c2937S 2) c2937tr.values = true := by
  decide +kernel
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 2) c2937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c2937tl c2937tr (by decide +kernel) c2937tl_closed c2937tr_closed
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 16159051217
noncomputable def c2938tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0c10fc0400c10f007cff00c0043301f33c3cf30f03c3cc30000c3c030f0cc3c3f0
noncomputable def c2938tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f0c3cc3cf30fc380c0e0cc38003300cc8f30d3fc34f00d3cf04ffc13f034000e
noncomputable def c2938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c2938tl c2938tr
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2938t⟩
theorem c2938tl_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tl.values = true := by
  decide +kernel
theorem c2938tr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tr.values = true := by
  decide +kernel
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c2938tl c2938tr (by decide +kernel) c2938tl_closed c2938tr_closed
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 17439051217
noncomputable def c2939tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccbf00d00cc833323c307f0c1000c3c03000304f00d
noncomputable def c2939tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0fc0c3f0f0fcfc3f0c3ccf0f30cc38f30efcc3bf0f3
noncomputable def c2939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c2939tl c2939tr
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2939t⟩
theorem c2939tl_closed : every (GhostNGram.checkLocal c2939M c2939S 2) c2939tl.values = true := by
  decide +kernel
theorem c2939tr_closed : every (GhostNGram.checkLocal c2939M c2939S 2) c2939tr.values = true := by
  decide +kernel
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 2) c2939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c2939tl c2939tr (by decide +kernel) c2939tl_closed c2939tr_closed
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 18719051217
noncomputable def c2940t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc330e0cccc30f33c304f00d000c3c030003040332
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2940t⟩
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 2) c2940t.values = true := by
  decide +kernel
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 22559051217
noncomputable def c2941tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c304fcc1f0fc3cff000307cf30f03c3cc30000c3c030f0cc3ccf0
noncomputable def c2941tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3030fc330e0fc3830f33cc34ff0d3ff04f00d3f0340332
noncomputable def c2941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c2941tl c2941tr
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2941t⟩
theorem c2941tl_closed : every (GhostNGram.checkLocal c2941M c2941S 2) c2941tl.values = true := by
  decide +kernel
theorem c2941tr_closed : every (GhostNGram.checkLocal c2941M c2941S 2) c2941tr.values = true := by
  decide +kernel
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 2) c2941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c2941tl c2941tr (by decide +kernel) c2941tl_closed c2941tr_closed
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 23839051217
noncomputable def c2942tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc007ccf0f0fc3cff0f0cc3cf30000c3c030f30c3c0f0
noncomputable def c2942tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc10f304fcc13cf0430c10cc043f0100304f0c1
noncomputable def c2942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c2942tll c2942tlr
noncomputable def c2942trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330e000380c0e00c3803323f034f30d3fc3400f2
noncomputable def c2942trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f0f3cc303f030fc0333003380033030cc30f3
noncomputable def c2942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2942trl c2942trr
noncomputable def c2942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c2942tl c2942tr
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2942t⟩
theorem c2942tll_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942tll.values = true := by
  decide +kernel
theorem c2942tlr_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942tlr.values = true := by
  decide +kernel
theorem c2942tl_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c2942tll c2942tlr (by decide +kernel) c2942tll_closed c2942tlr_closed
theorem c2942trl_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942trl.values = true := by
  decide +kernel
theorem c2942trr_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942trr.values = true := by
  decide +kernel
theorem c2942tr_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2942trl c2942trr (by decide +kernel) c2942trl_closed c2942trr_closed
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c2942tl c2942tr (by decide +kernel) c2942tl_closed c2942tr_closed
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 25119051217
noncomputable def c2943tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c3c33033cc3cf30330c3cc30000c0c030f00c0c330
noncomputable def c2943tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30400c10c304f0c10f0043301f0fc3cff00c0043f01
noncomputable def c2943tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c2943tll c2943tlr
noncomputable def c2943trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x38f30d3fc3403323c0343c0d3cf04ffc10c034fc0d
noncomputable def c2943trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f003cc30f30f3cc003300c38330e0fc380c33
noncomputable def c2943tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c2943trl c2943trr
noncomputable def c2943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c2943tl c2943tr
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2943t⟩
theorem c2943tll_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tll.values = true := by
  decide +kernel
theorem c2943tlr_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tlr.values = true := by
  decide +kernel
theorem c2943tl_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c2943tll c2943tlr (by decide +kernel) c2943tll_closed c2943tlr_closed
theorem c2943trl_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943trl.values = true := by
  decide +kernel
theorem c2943trr_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943trr.values = true := by
  decide +kernel
theorem c2943tr_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c2943trl c2943trr (by decide +kernel) c2943trl_closed c2943trr_closed
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c2943tl c2943tr (by decide +kernel) c2943tl_closed c2943tr_closed
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 805451277
noncomputable def c2944tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf3c000cc033c3000c303030c0cf0
noncomputable def c2944tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0340cdc334cc1f0040c1c307cc1
noncomputable def c2944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c2944tll c2944tlr
noncomputable def c2944trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323ccbfcd0f373cd3f34032
noncomputable def c2944trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcf8c3333cf33e30fbc3e0cf8f3e
noncomputable def c2944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2944trl c2944trr
noncomputable def c2944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2944tl c2944tr
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2944t⟩
theorem c2944tll_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tll.values = true := by
  decide +kernel
theorem c2944tlr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tlr.values = true := by
  decide +kernel
theorem c2944tl_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c2944tll c2944tlr (by decide +kernel) c2944tll_closed c2944tlr_closed
theorem c2944trl_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944trl.values = true := by
  decide +kernel
theorem c2944trr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944trr.values = true := by
  decide +kernel
theorem c2944tr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2944trl c2944trr (by decide +kernel) c2944trl_closed c2944trr_closed
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2944tl c2944tr (by decide +kernel) c2944tl_closed c2944tr_closed
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 805451477
noncomputable def c2945tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f303c03f0cf000c3030f0c3cf0
noncomputable def c2945tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf337cc103070c13307c0d
noncomputable def c2945tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c2945tll c2945tlr
noncomputable def c2945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333ccf3e0cfb33efcf8c3e3ccbf320cc8fcdff34c32cccbc3e
noncomputable def c2945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2945tl c2945tr
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2945t⟩
theorem c2945tll_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tll.values = true := by
  decide +kernel
theorem c2945tlr_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tlr.values = true := by
  decide +kernel
theorem c2945tl_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c2945tll c2945tlr (by decide +kernel) c2945tll_closed c2945tlr_closed
theorem c2945tr_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tr.values = true := by
  decide +kernel
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2945tl c2945tr (by decide +kernel) c2945tl_closed c2945tr_closed
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 808651217
noncomputable def c2946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e33cc3320cf8f3e3307cc100c30300307c0d
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2946t⟩
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946t.values = true := by
  decide +kernel
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 2091851217
noncomputable def c2947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc0f3cfbcf20cfbf3e0ccbcc1f0340c100c30303304cf2
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2947t⟩
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  decide +kernel
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 3371851217
noncomputable def c2948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbcc1f034c32f0040c100c3030c004cc1
noncomputable def c2948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ff3ef0cccf3f0f833e33cbcf230f8f3e
noncomputable def c2948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2948tl c2948tr
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2948t⟩
theorem c2948tl_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tl.values = true := by
  decide +kernel
theorem c2948tr_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tr.values = true := by
  decide +kernel
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2948tl c2948tr (by decide +kernel) c2948tl_closed c2948tr_closed
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 4651851217
noncomputable def c2949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccbc32f0370320ccb0c13307c0100c30300307cc1
noncomputable def c2949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f03fc33fcf8c3333cc33eccf8c3e33cbcf2f0f8f3e
noncomputable def c2949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2949tl c2949tr
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2949t⟩
theorem c2949tl_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tl.values = true := by
  decide +kernel
theorem c2949tr_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tr.values = true := by
  decide +kernel
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2949tl c2949tr (by decide +kernel) c2949tl_closed c2949tr_closed
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 5931851217
noncomputable def c2950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32ccc8f32f0cbc0d30c833233040c1c304c0100c3030f007cc1
noncomputable def c2950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfc0ff0cff3ec0cccf3ccfbc3e0cfb03ef3c803e30f8f3e
noncomputable def c2950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2950tl c2950tr
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2950t⟩
theorem c2950tl_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tl.values = true := by
  decide +kernel
theorem c2950tr_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tr.values = true := by
  decide +kernel
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2950tl c2950tr (by decide +kernel) c2950tl_closed c2950tr_closed
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 9771851217
noncomputable def c2951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ffcf8cf30cf8cf2f3c8f3ef037cc130340c100c30303304332
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2951t⟩
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  decide +kernel
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 11051851217
noncomputable def c2952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f307c0df0c80c100c3030f004cc1
noncomputable def c2952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffcfbc3333cc33ef3c8c3ef0f8f3e
noncomputable def c2952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2952tl c2952tr
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2952t⟩
theorem c2952tl_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952tl.values = true := by
  decide +kernel
theorem c2952tr_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952tr.values = true := by
  decide +kernel
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2952tl c2952tr (by decide +kernel) c2952tl_closed c2952tr_closed
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 12331851217
noncomputable def c2953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8cf2f034c32f0c80c13304c0100c3030f007cc1
noncomputable def c2953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0cccf3003cf3efcfbc3e00f8c3e0cf8033
noncomputable def c2953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2953tl c2953tr
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2953t⟩
theorem c2953tl_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953tl.values = true := by
  decide +kernel
theorem c2953tr_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953tr.values = true := by
  decide +kernel
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2953tl c2953tr (by decide +kernel) c2953tl_closed c2953tr_closed
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 16171851217
noncomputable def c2954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f307c0df0c80c100c3030f004cc1
noncomputable def c2954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffcfbc3333cc33ef3c8c3ef0f8f3e
noncomputable def c2954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2954tl c2954tr
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2954t⟩
theorem c2954tl_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tl.values = true := by
  decide +kernel
theorem c2954tr_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tr.values = true := by
  decide +kernel
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2954tl c2954tr (by decide +kernel) c2954tl_closed c2954tr_closed
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 17451851217
noncomputable def c2955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f307c0df0c80c100c3030f004cc1
noncomputable def c2955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffcfbc3333cc33ef3c8c3ef0f8f3e
noncomputable def c2955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2955tl c2955tr
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2955t⟩
theorem c2955tl_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tl.values = true := by
  decide +kernel
theorem c2955tr_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tr.values = true := by
  decide +kernel
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2955tl c2955tr (by decide +kernel) c2955tl_closed c2955tr_closed
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 18731851217
noncomputable def c2956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f307c0df0c80c100c3030f004cc1
noncomputable def c2956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffcfbc3333cc33ef3c8c3ef0f8f3e
noncomputable def c2956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2956tl c2956tr
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2956t⟩
theorem c2956tl_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tl.values = true := by
  decide +kernel
theorem c2956tr_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tr.values = true := by
  decide +kernel
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2956tl c2956tr (by decide +kernel) c2956tl_closed c2956tr_closed
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
noncomputable def c2957M : Machine 4 := unpackMachine4 23851851217
noncomputable def c2957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbc0df0c83320304cc100c3030f007cc1
noncomputable def c2957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfef0cccf33cfbf3e30fbc3e0cf8cfe
noncomputable def c2957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2957tl c2957tr
noncomputable def c2957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2957t⟩
theorem c2957tl_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957tl.values = true := by
  decide +kernel
theorem c2957tr_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957tr.values = true := by
  decide +kernel
theorem c2957t_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2957tl c2957tr (by decide +kernel) c2957tl_closed c2957tr_closed
noncomputable def c2957 : VerifiedNonhalting4 := ⟨c2957M,
  GhostNGram.check_neverHalts c2957M c2957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2957t_closed)⟩
noncomputable def c2958M : Machine 4 := unpackMachine4 815051217
noncomputable def c2958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf30cf8f3efcfbcc1f0340c100c30303304332
noncomputable def c2958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2958t⟩
theorem c2958t_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958t.values = true := by
  decide +kernel
noncomputable def c2958 : VerifiedNonhalting4 := ⟨c2958M,
  GhostNGram.check_neverHalts c2958M c2958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2958t_closed)⟩
noncomputable def c2959M : Machine 4 := unpackMachine4 821451477
noncomputable def c2959t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f33c03403320ccf800c1000c3c030033f0f0c1
noncomputable def c2959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2959t⟩
theorem c2959t_closed : every (GhostNGram.checkLocal c2959M c2959S 2) c2959t.values = true := by
  decide +kernel
noncomputable def c2959 : VerifiedNonhalting4 := ⟨c2959M,
  GhostNGram.check_neverHalts c2959M c2959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2959t_closed)⟩
noncomputable def c2960M : Machine 4 := unpackMachine4 821451597
noncomputable def c2960tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x304f0c130cf0cf3c033f3c3f0f3fc3c0f0000c3c030f33c0c03c
noncomputable def c2960tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3cc03f30ccf83f3e0c3cc30cd0f334f30d3ff04f00d3fc340332
noncomputable def c2960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c2960tl c2960tr
noncomputable def c2960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2960t⟩
theorem c2960tl_closed : every (GhostNGram.checkLocal c2960M c2960S 2) c2960tl.values = true := by
  decide +kernel
theorem c2960tr_closed : every (GhostNGram.checkLocal c2960M c2960S 2) c2960tr.values = true := by
  decide +kernel
theorem c2960t_closed : every (GhostNGram.checkLocal c2960M c2960S 2) c2960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c2960tl c2960tr (by decide +kernel) c2960tl_closed c2960tr_closed
noncomputable def c2960 : VerifiedNonhalting4 := ⟨c2960M,
  GhostNGram.check_neverHalts c2960M c2960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2960t_closed)⟩
noncomputable def c2961M : Machine 4 := unpackMachine4 824651297
noncomputable def c2961tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18a480002010000000c80400c0e34d7c003008d35f353c0234d7cd4f038d35f2f3e0000890bcf8000e343536000018000000000600f360000180d4d8000143000c0074d7c
noncomputable def c2961tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1798011a719de600469c400c0e9f76900011a7f1771a9c69fc5dd4f03a7dda71a98003a31c6a60001917536009f729c6a600018340000e9fc1d01e6000e8c71a98003645
noncomputable def c2961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32614909453) c2961tll c2961tlr
noncomputable def c2961trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x353b8234fce002e38d3f3a78d0074fce000e01d3f3818d0074fce002e08d3f3800000643829b140013e981798074e7d9de601c69c67798004e7d9de601d39f71a993eebb2
noncomputable def c2961trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x63401c674e78d00719d30634000e74c18d00119d39e34004674f53b809f9bb002e3a7e6ee6c5000048300014fbaf8b1a9d3eebe2000e000e64f53b8e9f9bb
noncomputable def c2961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3658119073742) c2961trl c2961trr
noncomputable def c2961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101334850161) c2961tl c2961tr
noncomputable def c2961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x74f809f1c6808d003a0071002200100018000), (unpackWindows 14 3 5 0x278d031ad4f0006353b8017c6a73bcc17980f3d4d936280038000), c2961t⟩
theorem c2961tll_closed : every (GhostNGram.checkLocal c2961M c2961S 2) c2961tll.values = true := by
  decide +kernel
theorem c2961tlr_closed : every (GhostNGram.checkLocal c2961M c2961S 2) c2961tlr.values = true := by
  decide +kernel
theorem c2961tl_closed : every (GhostNGram.checkLocal c2961M c2961S 2) c2961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32614909453) c2961tll c2961tlr (by decide +kernel) c2961tll_closed c2961tlr_closed
theorem c2961trl_closed : every (GhostNGram.checkLocal c2961M c2961S 2) c2961trl.values = true := by
  decide +kernel
theorem c2961trr_closed : every (GhostNGram.checkLocal c2961M c2961S 2) c2961trr.values = true := by
  decide +kernel
theorem c2961tr_closed : every (GhostNGram.checkLocal c2961M c2961S 2) c2961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3658119073742) c2961trl c2961trr (by decide +kernel) c2961trl_closed c2961trr_closed
theorem c2961t_closed : every (GhostNGram.checkLocal c2961M c2961S 2) c2961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101334850161) c2961tl c2961tr (by decide +kernel) c2961tl_closed c2961tr_closed
noncomputable def c2961 : VerifiedNonhalting4 := ⟨c2961M,
  GhostNGram.check_neverHalts c2961M c2961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2961t_closed)⟩
noncomputable def c2962M : Machine 4 := unpackMachine4 824651497
noncomputable def c2962t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc0ccd00cc8333e00304f0c1000c3c03000cf0f00d
noncomputable def c2962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2962t⟩
theorem c2962t_closed : every (GhostNGram.checkLocal c2962M c2962S 2) c2962t.values = true := by
  decide +kernel
noncomputable def c2962 : VerifiedNonhalting4 := ⟨c2962M,
  GhostNGram.check_neverHalts c2962M c2962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2962t_closed)⟩
noncomputable def c2963M : Machine 4 := unpackMachine4 4667851217
noncomputable def c2963tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff07ffc13cf04f0c1fc307f3c13c007c3f0f3fc3c0f0000c3c030f33c000c1
noncomputable def c2963tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf2f33c8f0f20c3cb30f2fc3c80332303c8c0323cc34ff0df00cbc0f2
noncomputable def c2963tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c2963tlll c2963tllr
noncomputable def c2963tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3fc83ff203fc8f3f2fcfc8cff20cfc8c3f2f0fcbfcf2cf3c8fcf200fcb33f2
noncomputable def c2963tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33e33cfb333ef0cf8333e3ccf8303ecc0f8c03e3ffcbfff2f00f8c33e
noncomputable def c2963tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c2963tlrl c2963tlrr
noncomputable def c2963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2963tll c2963tlr
noncomputable def c2963trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fbfcfe0f3f8ccfef33fb3cfef03f800fe303f8ff3e0fcfb3f3effcf80cfe
noncomputable def c2963trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffeffff83ffe33ffbcffecfff8f3fefcff833fe30ffbc3feccff80ffe
noncomputable def c2963trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2963trll c2963trlr
noncomputable def c2963trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cfcc33cff0ffcc3f3f0fffc3ff00fccc3f300f0c3cc3cf33c03cf30f
noncomputable def c2963trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3c3fcf3cf3ff3cfcff3ffccf0cf3f3ccffc33c3ccf3f33f33cf
noncomputable def c2963trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61647) c2963trrl c2963trrr
noncomputable def c2963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c2963trl c2963trr
noncomputable def c2963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249662) c2963tl c2963tr
noncomputable def c2963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c2963t⟩
theorem c2963tlll_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tlll.values = true := by
  decide +kernel
theorem c2963tllr_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tllr.values = true := by
  decide +kernel
theorem c2963tll_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c2963tlll c2963tllr (by decide +kernel) c2963tlll_closed c2963tllr_closed
theorem c2963tlrl_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tlrl.values = true := by
  decide +kernel
theorem c2963tlrr_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tlrr.values = true := by
  decide +kernel
theorem c2963tlr_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c2963tlrl c2963tlrr (by decide +kernel) c2963tlrl_closed c2963tlrr_closed
theorem c2963tl_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2963tll c2963tlr (by decide +kernel) c2963tll_closed c2963tlr_closed
theorem c2963trll_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963trll.values = true := by
  decide +kernel
theorem c2963trlr_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963trlr.values = true := by
  decide +kernel
theorem c2963trl_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2963trll c2963trlr (by decide +kernel) c2963trll_closed c2963trlr_closed
theorem c2963trrl_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963trrl.values = true := by
  decide +kernel
theorem c2963trrr_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963trrr.values = true := by
  decide +kernel
theorem c2963trr_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61647) c2963trrl c2963trrr (by decide +kernel) c2963trrl_closed c2963trrr_closed
theorem c2963tr_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c2963trl c2963trr (by decide +kernel) c2963trl_closed c2963trr_closed
theorem c2963t_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249662) c2963tl c2963tr (by decide +kernel) c2963tl_closed c2963tr_closed
noncomputable def c2963 : VerifiedNonhalting4 := ⟨c2963M,
  GhostNGram.check_neverHalts c2963M c2963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2963t_closed)⟩
noncomputable def c2964M : Machine 4 := unpackMachine4 5947851217
noncomputable def c2964tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf08006c9ae0000364de78003806c9ae00000190e0a1058003621ac16000d884000326f382ac160001034075800040d841600010360b4000018000000000600eb400001800000000c8040758003621
noncomputable def c2964tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x856a01b213eb5a806c84f01e001b213eb5800035b3000e364e0fcf0a806c84f3c20000d6ceb5a8d93ac2000e000d64cf0a8d93ac2ad6001b26b80780d93ac2856a364eb0a15800035b3
noncomputable def c2964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2291365497262) c2964tl c2964tr
noncomputable def c2964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1b2601b00018000), (unpackWindows 12 3 5 0xad6b0ad4f0ad6b085607840078560b841603ac0038000), c2964t⟩
theorem c2964tl_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964tl.values = true := by
  decide +kernel
theorem c2964tr_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964tr.values = true := by
  decide +kernel
theorem c2964t_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2291365497262) c2964tl c2964tr (by decide +kernel) c2964tl_closed c2964tr_closed
noncomputable def c2964 : VerifiedNonhalting4 := ⟨c2964M,
  GhostNGram.check_neverHalts c2964M c2964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2964t_closed)⟩
noncomputable def c2965M : Machine 4 := unpackMachine4 11067851217
noncomputable def c2965tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff0f03c3ccf0f0fc3c330000c3c030f30c3cf30
noncomputable def c2965tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc34fc0d3cc34ffc13c304fcc13cf04f00d
noncomputable def c2965tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2965tll c2965tlr
noncomputable def c2965trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf8033e0ccf8003e003c80cf200fc80c3e
noncomputable def c2965trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3f0f0c33c3c0f0c3cc3cf30c03c330f
noncomputable def c2965tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c2965trl c2965trr
noncomputable def c2965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2965tl c2965tr
noncomputable def c2965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2965t⟩
theorem c2965tll_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965tll.values = true := by
  decide +kernel
theorem c2965tlr_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965tlr.values = true := by
  decide +kernel
theorem c2965tl_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2965tll c2965tlr (by decide +kernel) c2965tll_closed c2965tlr_closed
theorem c2965trl_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965trl.values = true := by
  decide +kernel
theorem c2965trr_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965trr.values = true := by
  decide +kernel
theorem c2965tr_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c2965trl c2965trr (by decide +kernel) c2965trl_closed c2965trr_closed
theorem c2965t_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2965tl c2965tr (by decide +kernel) c2965tl_closed c2965tr_closed
noncomputable def c2965 : VerifiedNonhalting4 := ⟨c2965M,
  GhostNGram.check_neverHalts c2965M c2965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2965t_closed)⟩
noncomputable def c2966M : Machine 4 := unpackMachine4 12347851217
noncomputable def c2966tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc007ccf0f0fc3cff0f0cc3cf30000c3c030f30c3c0f0
noncomputable def c2966tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc0d3cf04ffc13c034f0c10cc043f0100304fcc1
noncomputable def c2966tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c2966tll c2966tlr
noncomputable def c2966trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfe030f8333e0fcf803f23fc340332003c8003e
noncomputable def c2966trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf0f03c030f0c33c000f030cc30f30f3cc300f
noncomputable def c2966tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c2966trl c2966trr
noncomputable def c2966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c2966tl c2966tr
noncomputable def c2966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2966t⟩
theorem c2966tll_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tll.values = true := by
  decide +kernel
theorem c2966tlr_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tlr.values = true := by
  decide +kernel
theorem c2966tl_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c2966tll c2966tlr (by decide +kernel) c2966tll_closed c2966tlr_closed
theorem c2966trl_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966trl.values = true := by
  decide +kernel
theorem c2966trr_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966trr.values = true := by
  decide +kernel
theorem c2966tr_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c2966trl c2966trr (by decide +kernel) c2966trl_closed c2966trr_closed
theorem c2966t_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c2966tl c2966tr (by decide +kernel) c2966tl_closed c2966tr_closed
noncomputable def c2966 : VerifiedNonhalting4 := ⟨c2966M,
  GhostNGram.check_neverHalts c2966M c2966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2966t_closed)⟩
noncomputable def c2967M : Machine 4 := unpackMachine4 16187851217
noncomputable def c2967tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc13c03400c13c304f3c1f33c3c3f0000c3c030f03c3cff0
noncomputable def c2967tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc30f30f3cc30ff0ccf83f3e3fc34033200fc80cfe
noncomputable def c2967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c2967tl c2967tr
noncomputable def c2967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2967t⟩
theorem c2967tl_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tl.values = true := by
  decide +kernel
theorem c2967tr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tr.values = true := by
  decide +kernel
theorem c2967t_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c2967tl c2967tr (by decide +kernel) c2967tl_closed c2967tr_closed
noncomputable def c2967 : VerifiedNonhalting4 := ⟨c2967M,
  GhostNGram.check_neverHalts c2967M c2967S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2967t_closed)⟩
noncomputable def c2968M : Machine 4 := unpackMachine4 17467851217
noncomputable def c2968tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c1f3fc000c13c307ccf0000c3c030f03c3c3f0
noncomputable def c2968tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33e03fc8f03e0ccf803323c034f30d3fc3403f2
noncomputable def c2968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c2968tll c2968tlr
noncomputable def c2968trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fe3f3f803fe0cff80cfe3fcf830fe3c3f83cfe
noncomputable def c2968trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc3cff0cffc3cf30fff8fffe0c3cc30ff
noncomputable def c2968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2968trl c2968trr
noncomputable def c2968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c2968tl c2968tr
noncomputable def c2968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2968t⟩
theorem c2968tll_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968tll.values = true := by
  decide +kernel
theorem c2968tlr_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968tlr.values = true := by
  decide +kernel
theorem c2968tl_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c2968tll c2968tlr (by decide +kernel) c2968tll_closed c2968tlr_closed
theorem c2968trl_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968trl.values = true := by
  decide +kernel
theorem c2968trr_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968trr.values = true := by
  decide +kernel
theorem c2968tr_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2968trl c2968trr (by decide +kernel) c2968trl_closed c2968trr_closed
theorem c2968t_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c2968tl c2968tr (by decide +kernel) c2968tl_closed c2968tr_closed
noncomputable def c2968 : VerifiedNonhalting4 := ⟨c2968M,
  GhostNGram.check_neverHalts c2968M c2968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2968t_closed)⟩
noncomputable def c2969M : Machine 4 := unpackMachine4 18747851217
noncomputable def c2969tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15abce080000d9379e8c56000d88400000643820000c9bce08075800040d8c5600010362b4000018000000000600eb400001800000000c8040758003621
noncomputable def c2969tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8c62c9d6b18003ceb5ac6000ec9d6b18078b275ac63c62c9d6b180788d93ac63c62364eb18f18806c9ae00015ad5e78003806c9ae8c6201b26ba3188d93ac6
noncomputable def c2969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82532254) c2969tll c2969tlr
noncomputable def c2969trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf3ad62fc003d6b58bf3c62000d6ce31880035b3000e364e2fcf18d6b5ac68c635ad6b18003d6b5ac63c633ad6b1a318ceb5ac601e35ad6b180038003593
noncomputable def c2969trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c635ad635e318d6b58d73c633ad635e318ceb58d701e35ad635cf18b2758d78c62c9d635e3188d938d78c6201b233cf188d938d701e2c9d635c078ceb58d7
noncomputable def c2969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346917071) c2969trl c2969trr
noncomputable def c2969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32429005510) c2969tl c2969tr
noncomputable def c2969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x15ad675ab2751b2601b00018000), (unpackWindows 7 3 5 0x118c4f1880f18c5603ac0038000), c2969t⟩
theorem c2969tll_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tll.values = true := by
  decide +kernel
theorem c2969tlr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tlr.values = true := by
  decide +kernel
theorem c2969tl_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82532254) c2969tll c2969tlr (by decide +kernel) c2969tll_closed c2969tlr_closed
theorem c2969trl_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969trl.values = true := by
  decide +kernel
theorem c2969trr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969trr.values = true := by
  decide +kernel
theorem c2969tr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346917071) c2969trl c2969trr (by decide +kernel) c2969trl_closed c2969trr_closed
theorem c2969t_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32429005510) c2969tl c2969tr (by decide +kernel) c2969tl_closed c2969tr_closed
noncomputable def c2969 : VerifiedNonhalting4 := ⟨c2969M,
  GhostNGram.check_neverHalts c2969M c2969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2969t_closed)⟩
noncomputable def c2970M : Machine 4 := unpackMachine4 23867851217
noncomputable def c2970tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30d3fc34ffc13c304f3c13c037c3f0f3fc3c0f0000c3c030f33c000c1
noncomputable def c2970tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffc30ff0c3cc3cf30f3fc0cfe00ff8333e00fc80ff20fcf80ffe
noncomputable def c2970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2970tl c2970tr
noncomputable def c2970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2970t⟩
theorem c2970tl_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970tl.values = true := by
  decide +kernel
theorem c2970tr_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970tr.values = true := by
  decide +kernel
theorem c2970t_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2970tl c2970tr (by decide +kernel) c2970tl_closed c2970tr_closed
noncomputable def c2970 : VerifiedNonhalting4 := ⟨c2970M,
  GhostNGram.check_neverHalts c2970M c2970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2970t_closed)⟩
noncomputable def c2971M : Machine 4 := unpackMachine4 4671051217
noncomputable def c2971tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc100304f0c10cf04c3f0000c3c030303c0cff0
noncomputable def c2971tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf03cf830f3033cc033e0cc343f0d00cc8333e
noncomputable def c2971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c2971tl c2971tr
noncomputable def c2971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c2971t⟩
theorem c2971tl_closed : every (GhostNGram.checkLocal c2971M c2971S 2) c2971tl.values = true := by
  decide +kernel
theorem c2971tr_closed : every (GhostNGram.checkLocal c2971M c2971S 2) c2971tr.values = true := by
  decide +kernel
theorem c2971t_closed : every (GhostNGram.checkLocal c2971M c2971S 2) c2971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c2971tl c2971tr (by decide +kernel) c2971tl_closed c2971tr_closed
noncomputable def c2971 : VerifiedNonhalting4 := ⟨c2971M,
  GhostNGram.check_neverHalts c2971M c2971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2971t_closed)⟩
noncomputable def c2972M : Machine 4 := unpackMachine4 5951051217
noncomputable def c2972tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9a35ad6c006e801b5b0009a0dad6c006e836b5b025ba00036c000000000600ef50000180b3d4000060009a006d6c0
noncomputable def c2972tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4b5ad85104b601b61440048dad851003636b614407780038290000000c804077800050d959e00014365678003829
noncomputable def c2972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 118704756416) c2972tll c2972tlr
noncomputable def c2972trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12b0070cbe00000190e0800035b0ca6000e01c32f8004b5b0a6504b601c29940048db0a65003636c299400db5b0a65
noncomputable def c2972trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2401c2d9c0003619dcb0024386776c0000e1991f0000d6c33b80003619483000e000de4c12b00037c3
noncomputable def c2972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2430274798) c2972trl c2972trr
noncomputable def c2972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3680163921) c2972tl c2972tr
noncomputable def c2972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6b6036c003835ad1b5a01b40018000), (unpackWindows 9 3 5 0x25b003609580094acf01de00240038000), c2972t⟩
theorem c2972tll_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tll.values = true := by
  decide +kernel
theorem c2972tlr_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tlr.values = true := by
  decide +kernel
theorem c2972tl_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 118704756416) c2972tll c2972tlr (by decide +kernel) c2972tll_closed c2972tlr_closed
theorem c2972trl_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972trl.values = true := by
  decide +kernel
theorem c2972trr_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972trr.values = true := by
  decide +kernel
theorem c2972tr_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2430274798) c2972trl c2972trr (by decide +kernel) c2972trl_closed c2972trr_closed
theorem c2972t_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3680163921) c2972tl c2972tr (by decide +kernel) c2972tl_closed c2972tr_closed
noncomputable def c2972 : VerifiedNonhalting4 := ⟨c2972M,
  GhostNGram.check_neverHalts c2972M c2972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2972t_closed)⟩
noncomputable def c2973M : Machine 4 := unpackMachine4 8511051217
noncomputable def c2973tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3307cff000304f0c1f03c3ccf0000c3c03000cc3c3f0
noncomputable def c2973tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c3f3e0c3cc3cf33fc3403323ff04f00d3cc34333e
noncomputable def c2973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c2973tl c2973tr
noncomputable def c2973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2973t⟩
theorem c2973tl_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973tl.values = true := by
  decide +kernel
theorem c2973tr_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973tr.values = true := by
  decide +kernel
theorem c2973t_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c2973tl c2973tr (by decide +kernel) c2973tl_closed c2973tr_closed
noncomputable def c2973 : VerifiedNonhalting4 := ⟨c2973M,
  GhostNGram.check_neverHalts c2973M c2973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2973t_closed)⟩
noncomputable def c2974M : Machine 4 := unpackMachine4 9791051217
noncomputable def c2974tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf04ffc100304f0c13f307c3f0f3fc3c0f0000c3c030f33c00301
noncomputable def c2974tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf30333c33330fccc30f300cc8333e3cc34ff0d030c83f3e
noncomputable def c2974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c2974tl c2974tr
noncomputable def c2974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2974t⟩
theorem c2974tl_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974tl.values = true := by
  decide +kernel
theorem c2974tr_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974tr.values = true := by
  decide +kernel
theorem c2974t_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c2974tl c2974tr (by decide +kernel) c2974tl_closed c2974tr_closed
noncomputable def c2974 : VerifiedNonhalting4 := ⟨c2974M,
  GhostNGram.check_neverHalts c2974M c2974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2974t_closed)⟩
noncomputable def c2975M : Machine 4 := unpackMachine4 11071051217
noncomputable def c2975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c1f3fc000c13c307ccf0000c3c030f03c3c3f0
noncomputable def c2975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf0fcf830f30f3cc03323c034f30d3fc34333e
noncomputable def c2975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c2975tl c2975tr
noncomputable def c2975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2975t⟩
theorem c2975tl_closed : every (GhostNGram.checkLocal c2975M c2975S 2) c2975tl.values = true := by
  decide +kernel
theorem c2975tr_closed : every (GhostNGram.checkLocal c2975M c2975S 2) c2975tr.values = true := by
  decide +kernel
theorem c2975t_closed : every (GhostNGram.checkLocal c2975M c2975S 2) c2975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c2975tl c2975tr (by decide +kernel) c2975tl_closed c2975tr_closed
noncomputable def c2975 : VerifiedNonhalting4 := ⟨c2975M,
  GhostNGram.check_neverHalts c2975M c2975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2975t_closed)⟩
noncomputable def c2976M : Machine 4 := unpackMachine4 12351051217
noncomputable def c2976tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf043cc10cf0430c1f3fc000c13c307c3f0f33c0c3f0f03c00030f00c0c0f0333c0cff0
noncomputable def c2976tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c0cf30f3cc033303cf83f3e0c3cc033e3fc3403323cc34ffc13c034330d0fc34333e
noncomputable def c2976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c2976tl c2976tr
noncomputable def c2976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2976t⟩
theorem c2976tl_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976tl.values = true := by
  decide +kernel
theorem c2976tr_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976tr.values = true := by
  decide +kernel
theorem c2976t_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c2976tl c2976tr (by decide +kernel) c2976tl_closed c2976tr_closed
noncomputable def c2976 : VerifiedNonhalting4 := ⟨c2976M,
  GhostNGram.check_neverHalts c2976M c2976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2976t_closed)⟩
noncomputable def c2977M : Machine 4 := unpackMachine4 16191051217
noncomputable def c2977tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc100304f0c10cf04c3f0000c3c030303c0cff0
noncomputable def c2977tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc30f3033cc333e0cc343f0d00cc80f3e
noncomputable def c2977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c2977tl c2977tr
noncomputable def c2977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c2977t⟩
theorem c2977tl_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977tl.values = true := by
  decide +kernel
theorem c2977tr_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977tr.values = true := by
  decide +kernel
theorem c2977t_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c2977tl c2977tr (by decide +kernel) c2977tl_closed c2977tr_closed
noncomputable def c2977 : VerifiedNonhalting4 := ⟨c2977M,
  GhostNGram.check_neverHalts c2977M c2977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2977t_closed)⟩
noncomputable def c2978M : Machine 4 := unpackMachine4 17471051217
noncomputable def c2978t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff00cc8333e0c3ccf0c1000c3c03000304f00d
noncomputable def c2978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2978t⟩
theorem c2978t_closed : every (GhostNGram.checkLocal c2978M c2978S 2) c2978t.values = true := by
  decide +kernel
noncomputable def c2978 : VerifiedNonhalting4 := ⟨c2978M,
  GhostNGram.check_neverHalts c2978M c2978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2978t_closed)⟩
noncomputable def c2979M : Machine 4 := unpackMachine4 18751051217
noncomputable def c2979tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccfbf00d00cc8333e3c307f0c1000c3c03000304f00d
noncomputable def c2979tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fc0cff0f3fcfcff0ccfcf33f0c3ccf0f3fc3cff33f
noncomputable def c2979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c2979tl c2979tr
noncomputable def c2979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2979t⟩
theorem c2979tl_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979tl.values = true := by
  decide +kernel
theorem c2979tr_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979tr.values = true := by
  decide +kernel
theorem c2979t_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c2979tl c2979tr (by decide +kernel) c2979tl_closed c2979tr_closed
noncomputable def c2979 : VerifiedNonhalting4 := ⟨c2979M,
  GhostNGram.check_neverHalts c2979M c2979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2979t_closed)⟩
noncomputable def c2980M : Machine 4 := unpackMachine4 779859217
noncomputable def c2980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f03703230c80c100c3001f0070c1
noncomputable def c2980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccc0eccc8f32fccbc0e
noncomputable def c2980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2980tl c2980tr
noncomputable def c2980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2980t⟩
theorem c2980tl_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tl.values = true := by
  decide +kernel
theorem c2980tr_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tr.values = true := by
  decide +kernel
theorem c2980t_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2980tl c2980tr (by decide +kernel) c2980tl_closed c2980tr_closed
noncomputable def c2980 : VerifiedNonhalting4 := ⟨c2980M,
  GhostNGram.check_neverHalts c2980M c2980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2980t_closed)⟩
noncomputable def c2981M : Machine 4 := unpackMachine4 789459277
noncomputable def c2981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb03203070c1f037c0cc00700c00c000c3033c01
noncomputable def c2981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc0e30cfc333ccbf32f0c8332ccc8c0e
noncomputable def c2981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2981tl c2981tr
noncomputable def c2981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2981t⟩
theorem c2981tl_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981tl.values = true := by
  decide +kernel
theorem c2981tr_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981tr.values = true := by
  decide +kernel
theorem c2981t_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2981tl c2981tr (by decide +kernel) c2981tl_closed c2981tr_closed
noncomputable def c2981 : VerifiedNonhalting4 := ⟨c2981M,
  GhostNGram.check_neverHalts c2981M c2981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2981t_closed)⟩
noncomputable def c2982M : Machine 4 := unpackMachine4 789459477
noncomputable def c2982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f03bc330cc8c32f0c8c0e0307001f004c3c00c003cf0f3c0d
noncomputable def c2982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2982t⟩
theorem c2982t_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982t.values = true := by
  decide +kernel
noncomputable def c2982 : VerifiedNonhalting4 := ⟨c2982M,
  GhostNGram.check_neverHalts c2982M c2982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2982t_closed)⟩
noncomputable def c2983M : Machine 4 := unpackMachine4 811859217
noncomputable def c2983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30cc8c3ef0fbc0d30cbc0100c30010307c32
noncomputable def c2983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2983t⟩
theorem c2983t_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983t.values = true := by
  decide +kernel
noncomputable def c2983 : VerifiedNonhalting4 := ⟨c2983M,
  GhostNGram.check_neverHalts c2983M c2983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2983t_closed)⟩
noncomputable def c2984M : Machine 4 := unpackMachine4 773467217
noncomputable def c2984tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc337f00d3c337c3c1cc30403c13c037c0c13c00400c1003c00030c00c0c030c03c030c1
noncomputable def c2984tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfcff0f30cfcf303300c3bc30e0c3cc300effccbc00e03cc803323cccbf3323fccb300e
noncomputable def c2984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2984tl c2984tr
noncomputable def c2984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2984t⟩
theorem c2984tl_closed : every (GhostNGram.checkLocal c2984M c2984S 2) c2984tl.values = true := by
  decide +kernel
theorem c2984tr_closed : every (GhostNGram.checkLocal c2984M c2984S 2) c2984tr.values = true := by
  decide +kernel
theorem c2984t_closed : every (GhostNGram.checkLocal c2984M c2984S 2) c2984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2984tl c2984tr (by decide +kernel) c2984tl_closed c2984tr_closed
noncomputable def c2984 : VerifiedNonhalting4 := ⟨c2984M,
  GhostNGram.check_neverHalts c2984M c2984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2984t_closed)⟩
noncomputable def c2985M : Machine 4 := unpackMachine4 776667217
noncomputable def c2985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f03703230c80c100c3001f0070c1
noncomputable def c2985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccc0eccc8f32fccbc0e
noncomputable def c2985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2985tl c2985tr
noncomputable def c2985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2985t⟩
theorem c2985tl_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tl.values = true := by
  decide +kernel
theorem c2985tr_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tr.values = true := by
  decide +kernel
theorem c2985t_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2985tl c2985tr (by decide +kernel) c2985tl_closed c2985tr_closed
noncomputable def c2985 : VerifiedNonhalting4 := ⟨c2985M,
  GhostNGram.check_neverHalts c2985M c2985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2985t_closed)⟩
noncomputable def c2986M : Machine 4 := unpackMachine4 779867217
noncomputable def c2986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf33038f32fccbc0e0ccbc0dc0c80c100c3c01c307332
noncomputable def c2986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2986t⟩
theorem c2986t_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986t.values = true := by
  decide +kernel
noncomputable def c2986 : VerifiedNonhalting4 := ⟨c2986M,
  GhostNGram.check_neverHalts c2986M c2986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2986t_closed)⟩
noncomputable def c2987M : Machine 4 := unpackMachine4 783067217
noncomputable def c2987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccb0320ccb33203070c100c0c01f007c0d
noncomputable def c2987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c0ccc3333cfc0e003b00e3038033
noncomputable def c2987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2987tl c2987tr
noncomputable def c2987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2987t⟩
theorem c2987tl_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987tl.values = true := by
  decide +kernel
theorem c2987tr_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987tr.values = true := by
  decide +kernel
theorem c2987t_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2987tl c2987tr (by decide +kernel) c2987tl_closed c2987tr_closed
noncomputable def c2987 : VerifiedNonhalting4 := ⟨c2987M,
  GhostNGram.check_neverHalts c2987M c2987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2987t_closed)⟩
noncomputable def c2988M : Machine 4 := unpackMachine4 789467237
noncomputable def c2988tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00d00307c0c13c037c00c000c3003000030f001
noncomputable def c2988tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cf30330c3cc300e00cc8f332fcccb300e
noncomputable def c2988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2988tl c2988tr
noncomputable def c2988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2988t⟩
theorem c2988tl_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988tl.values = true := by
  decide +kernel
theorem c2988tr_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988tr.values = true := by
  decide +kernel
theorem c2988t_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2988tl c2988tr (by decide +kernel) c2988tl_closed c2988tr_closed
noncomputable def c2988 : VerifiedNonhalting4 := ⟨c2988M,
  GhostNGram.check_neverHalts c2988M c2988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2988t_closed)⟩
noncomputable def c2989M : Machine 4 := unpackMachine4 789467257
noncomputable def c2989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034032f0040c1c307c0c000700c00c000c3033001
noncomputable def c2989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f038c33f0ccf32fcc833230cbc32ccc8c0e
noncomputable def c2989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2989tl c2989tr
noncomputable def c2989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2989t⟩
theorem c2989tl_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tl.values = true := by
  decide +kernel
theorem c2989tr_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tr.values = true := by
  decide +kernel
theorem c2989t_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2989tl c2989tr (by decide +kernel) c2989tl_closed c2989tr_closed
noncomputable def c2989 : VerifiedNonhalting4 := ⟨c2989M,
  GhostNGram.check_neverHalts c2989M c2989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2989t_closed)⟩
noncomputable def c2990M : Machine 4 := unpackMachine4 789467277
noncomputable def c2990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80c1c307c0d3033c0c00c000cc033c01
noncomputable def c2990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f038c3333cff320ccb3323cc8c0e
noncomputable def c2990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2990tl c2990tr
noncomputable def c2990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2990t⟩
theorem c2990tl_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tl.values = true := by
  decide +kernel
theorem c2990tr_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tr.values = true := by
  decide +kernel
theorem c2990t_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2990tl c2990tr (by decide +kernel) c2990tl_closed c2990tr_closed
noncomputable def c2990 : VerifiedNonhalting4 := ⟨c2990M,
  GhostNGram.check_neverHalts c2990M c2990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2990t_closed)⟩
noncomputable def c2991M : Machine 4 := unpackMachine4 789467297
noncomputable def c2991tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c3cc30fc0c00c30c30c03030cc0c0c030000c30030f00c0f030
noncomputable def c2991tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0cf3033c00c030330c0c00033000ccf0c0fc30ff0c0c00c
noncomputable def c2991tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15408) c2991tlll c2991tllr
noncomputable def c2991tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0304c0c10cc04f30100304f0010f007fc0ccf030fc0c0c004fc01
noncomputable def c2991tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300cd30334fc0dff03400cdfc304f00d0c30730c13c307f00d
noncomputable def c2991tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245953) c2991tlrl c2991tlrr
noncomputable def c2991tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c2991tll c2991tlr
noncomputable def c2991trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccb3332c0cc8c332f0ccbc032f30c8f0cd0c33730cdfc3340332
noncomputable def c2991trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0ef303b300e0303b0c0e3003bc00efccc8000ec0038300e
noncomputable def c2991trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c2991trll c2991trlr
noncomputable def c2991trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00cf30333cc3bf30e000cfc30e0cc3b030ecf038030e30c3b330e
noncomputable def c2991trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc3cf33330c3cf30f3c0cccc333c30cf3c3300ccfc333
noncomputable def c2991trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c2991trrl c2991trrr
noncomputable def c2991tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c2991trl c2991trr
noncomputable def c2991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2991tl c2991tr
noncomputable def c2991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2991t⟩
theorem c2991tlll_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tlll.values = true := by
  decide +kernel
theorem c2991tllr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tllr.values = true := by
  decide +kernel
theorem c2991tll_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15408) c2991tlll c2991tllr (by decide +kernel) c2991tlll_closed c2991tllr_closed
theorem c2991tlrl_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tlrl.values = true := by
  decide +kernel
theorem c2991tlrr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tlrr.values = true := by
  decide +kernel
theorem c2991tlr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245953) c2991tlrl c2991tlrr (by decide +kernel) c2991tlrl_closed c2991tlrr_closed
theorem c2991tl_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c2991tll c2991tlr (by decide +kernel) c2991tll_closed c2991tlr_closed
theorem c2991trll_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991trll.values = true := by
  decide +kernel
theorem c2991trlr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991trlr.values = true := by
  decide +kernel
theorem c2991trl_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c2991trll c2991trlr (by decide +kernel) c2991trll_closed c2991trlr_closed
theorem c2991trrl_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991trrl.values = true := by
  decide +kernel
theorem c2991trrr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991trrr.values = true := by
  decide +kernel
theorem c2991trr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c2991trrl c2991trrr (by decide +kernel) c2991trrl_closed c2991trrr_closed
theorem c2991tr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c2991trl c2991trr (by decide +kernel) c2991trl_closed c2991trr_closed
theorem c2991t_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2991tl c2991tr (by decide +kernel) c2991tl_closed c2991tr_closed
noncomputable def c2991 : VerifiedNonhalting4 := ⟨c2991M,
  GhostNGram.check_neverHalts c2991M c2991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2991t_closed)⟩
noncomputable def c2992M : Machine 4 := unpackMachine4 789467337
noncomputable def c2992tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c007c00c03033cc0ccc0c0f030000c3c0300c0c0000c
noncomputable def c2992tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cd00337c0cd0c334f00d3cc0400c13c304fc0d
noncomputable def c2992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64513) c2992tll c2992tlr
noncomputable def c2992trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3038300ecc0380c0e0003b000ef30c80332f0cc8c00e
noncomputable def c2992trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f3cf0cf33330c3cf330e0f03b3c0e0cc3b3033
noncomputable def c2992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c2992trl c2992trr
noncomputable def c2992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2992tl c2992tr
noncomputable def c2992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c2992t⟩
theorem c2992tll_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tll.values = true := by
  decide +kernel
theorem c2992tlr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tlr.values = true := by
  decide +kernel
theorem c2992tl_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64513) c2992tll c2992tlr (by decide +kernel) c2992tll_closed c2992tlr_closed
theorem c2992trl_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992trl.values = true := by
  decide +kernel
theorem c2992trr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992trr.values = true := by
  decide +kernel
theorem c2992tr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c2992trl c2992trr (by decide +kernel) c2992trl_closed c2992trr_closed
theorem c2992t_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2992tl c2992tr (by decide +kernel) c2992tl_closed c2992tr_closed
noncomputable def c2992 : VerifiedNonhalting4 := ⟨c2992M,
  GhostNGram.check_neverHalts c2992M c2992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2992t_closed)⟩
noncomputable def c2993M : Machine 4 := unpackMachine4 789467357
noncomputable def c2993t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f30c0cf30330c03bc03200ccb300e3c034f00100307c00c000c0000c000040032
noncomputable def c2993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3f00), c2993t⟩
theorem c2993t_closed : every (GhostNGram.checkLocal c2993M c2993S 2) c2993t.values = true := by
  decide +kernel
noncomputable def c2993 : VerifiedNonhalting4 := ⟨c2993M,
  GhostNGram.check_neverHalts c2993M c2993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2993t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
