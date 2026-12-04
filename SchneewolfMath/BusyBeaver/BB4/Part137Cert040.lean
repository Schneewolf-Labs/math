import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2918M : Machine 4 := unpackMachine4 1205395357
noncomputable def c2918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfffe33cfcfe3fcbc3e0ff83320f0433d3f300300fc0ccc0304cf2
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2918t⟩
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  decide +kernel
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 181435357
noncomputable def c2919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccf2f0fbf3e00f433d00c0ccc0304332
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2919t⟩
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  decide +kernel
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 245435357
noncomputable def c2920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83c10cf4fcc00c00f033300c1
noncomputable def c2920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcfefff833e3fc803ef0fbf3e
noncomputable def c2920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2920tl c2920tr
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2920t⟩
theorem c2920tl_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tl.values = true := by
  decide +kernel
theorem c2920tr_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tr.values = true := by
  decide +kernel
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2920tl c2920tr (by decide +kernel) c2920tl_closed c2920tr_closed
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 437435357
noncomputable def c2921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccf2f0fbf3e030433d00c03303330332
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2921t⟩
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  decide +kernel
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 565435357
noncomputable def c2922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333cbc3efcf833d00c0ccc0304332
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2922t⟩
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  decide +kernel
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 629435357
noncomputable def c2923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303030fc3efcf80030cf433200c0ccc0304cf2
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2923t⟩
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  decide +kernel
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 757435357
noncomputable def c2924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf80f30cc8cf2f0f80c100f4f0c00c0c0c333033d
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2924t⟩
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  decide +kernel
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 1077435357
noncomputable def c2925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f3fbffef0f8cf23fcbf3e0cf40c10f04ccc00c03f03f30332
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2925t⟩
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  decide +kernel
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 1141435357
noncomputable def c2926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff80f3fcf8ff2f0fbcfe0cc83c10cf4fcc00c0ccc0304cf2
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2926t⟩
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  decide +kernel
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 1269435357
noncomputable def c2927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f3f3fbc3efcfbffe33c833d0cc8fcc00c0ccc0304ff2
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2927t⟩
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  decide +kernel
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 53283377
noncomputable def c2928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbffe0cf8ff2f0fbf3e0cc80c10f04ccc00c00f03f30cf2
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2928t⟩
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928t.values = true := by
  decide +kernel
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 1333283397
noncomputable def c2929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff830ff0f8cf23fcbcfe0f04fcc03043f000c00f03330332
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2929t⟩
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  decide +kernel
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 2613283397
noncomputable def c2930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f33cbc3e03040303330332
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2930t⟩
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  decide +kernel
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 3957283397
noncomputable def c2931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33203c8fcc03043c10330ccc00c00f00fc03cc
noncomputable def c2931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cffefff8303f0f8cfe0fc8ff230fbcfe
noncomputable def c2931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2931tl c2931tr
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2931t⟩
theorem c2931tl_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tl.values = true := by
  decide +kernel
theorem c2931tr_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tr.values = true := by
  decide +kernel
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2931tl c2931tr (by decide +kernel) c2931tl_closed c2931tr_closed
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 4149283397
noncomputable def c2932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf23ccbf320cc8c32f0cb332c307ccc03070cc00c00cc3330032
noncomputable def c2932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0f003c0c3c30c30f3c0c303cc0cc3e33cbcf2f0fbf03
noncomputable def c2932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2932tl c2932tr
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2932t⟩
theorem c2932tl_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tl.values = true := by
  decide +kernel
theorem c2932tr_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tr.values = true := by
  decide +kernel
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2932tl c2932tr (by decide +kernel) c2932tl_closed c2932tr_closed
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 4277283397
noncomputable def c2933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030c3cf3e30fbc3efcf833203c8ccc00c00cc0304cf2
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2933t⟩
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  decide +kernel
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 4405283397
noncomputable def c2934tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cc0030403cc30f3033cc3033030cc000c000f000330f0cc
noncomputable def c2934tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f230fc8c0f20c3c8f0f203cc83f32030c803320ccc800f2
noncomputable def c2934tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c2934tll c2934tlr
noncomputable def c2934trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc3e0c3f83c3ecf0f8fc3e3c0fbf03e3cfc8303ecc0f80c3e
noncomputable def c2934trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c030f0cc3c0f0f0cc0c0f033c3fbf0fe00c0c3f03
noncomputable def c2934tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c2934trl c2934trr
noncomputable def c2934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2934tl c2934tr
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0x3c3300), c2934t⟩
theorem c2934tll_closed : every (GhostNGram.checkLocal c2934M c2934S 2) c2934tll.values = true := by
  decide +kernel
theorem c2934tlr_closed : every (GhostNGram.checkLocal c2934M c2934S 2) c2934tlr.values = true := by
  decide +kernel
theorem c2934tl_closed : every (GhostNGram.checkLocal c2934M c2934S 2) c2934tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c2934tll c2934tlr (by decide +kernel) c2934tll_closed c2934tlr_closed
theorem c2934trl_closed : every (GhostNGram.checkLocal c2934M c2934S 2) c2934trl.values = true := by
  decide +kernel
theorem c2934trr_closed : every (GhostNGram.checkLocal c2934M c2934S 2) c2934trr.values = true := by
  decide +kernel
theorem c2934tr_closed : every (GhostNGram.checkLocal c2934M c2934S 2) c2934tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c2934trl c2934trr (by decide +kernel) c2934trl_closed c2934trr_closed
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 2) c2934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2934tl c2934tr (by decide +kernel) c2934tl_closed c2934tr_closed
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 4661283397
noncomputable def c2935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf233c8fc133043c10cc83cc3f300cc00c00f033300c1
noncomputable def c2935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc30ff3f8ffefff8f3efcfbc3e3fc8c3e0cf8cfe
noncomputable def c2935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2935tl c2935tr
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2935t⟩
theorem c2935tl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tl.values = true := by
  decide +kernel
theorem c2935tr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tr.values = true := by
  decide +kernel
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2935tl c2935tr (by decide +kernel) c2935tl_closed c2935tr_closed
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 4789283397
noncomputable def c2936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf23ccbf320cc8c32f0cb332c307ccc03070cc00c00cc3333032
noncomputable def c2936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff03ccf3f3cc30f3ccc333ccccc3e33cbcf2f0fbf33
noncomputable def c2936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2936tl c2936tr
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2936t⟩
theorem c2936tl_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tl.values = true := by
  decide +kernel
theorem c2936tr_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tr.values = true := by
  decide +kernel
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2936tl c2936tr (by decide +kernel) c2936tl_closed c2936tr_closed
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 4917283397
noncomputable def c2937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf233c80c10f0433233303cc00c00f00330fcc
noncomputable def c2937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3fcfe3ffbffe3cfbf3e3fc8c3ef0f8cfe
noncomputable def c2937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2937tl c2937tr
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2937t⟩
theorem c2937tl_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tl.values = true := by
  decide +kernel
theorem c2937tr_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tr.values = true := by
  decide +kernel
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2937tl c2937tr (by decide +kernel) c2937tl_closed c2937tr_closed
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 4981283397
noncomputable def c2938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3cf3e30fbc3efcf833203c8ccc00c00cc0304cf2
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2938t⟩
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  decide +kernel
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 5045283397
noncomputable def c2939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3cf3e30fbc3efcf833203c8ccc00c00cc0304cf2
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2939t⟩
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939t.values = true := by
  decide +kernel
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 5109283397
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc833203c8cf20f30fcc00c00cc33300c1
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30c3fffe0ccc0f333fbcfef0f8f3efcf8ffe
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 5237283397
noncomputable def c2941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc3e000c0c3030433200c000c3330cf2
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2941t⟩
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  decide +kernel
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 5365283397
noncomputable def c2942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203043c10cc8ccc00c00f00fc0fcc
noncomputable def c2942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffff80c30f0fcfe00fbc3e03f83fe
noncomputable def c2942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2942tl c2942tr
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2942t⟩
theorem c2942tl_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tl.values = true := by
  decide +kernel
theorem c2942tr_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tr.values = true := by
  decide +kernel
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2942tl c2942tr (by decide +kernel) c2942tl_closed c2942tr_closed
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 5557283397
noncomputable def c2943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc3efcf80c3030433200c03303330cf2
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2943t⟩
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943t.values = true := by
  decide +kernel
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 5621283397
noncomputable def c2944tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3013f33fcc0004ccc00c00f00333ccc
noncomputable def c2944tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccbc320cc8032fc040c10f04c32
noncomputable def c2944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c2944tll c2944tlr
noncomputable def c2944trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe30fbc3efcfbff233cbcf23fc803e
noncomputable def c2944trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3c3c30c0c0c3c30f3c3
noncomputable def c2944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2944trl c2944trr
noncomputable def c2944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2944tl c2944tr
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2944t⟩
theorem c2944tll_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tll.values = true := by
  decide +kernel
theorem c2944tlr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tlr.values = true := by
  decide +kernel
theorem c2944tl_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c2944tll c2944tlr (by decide +kernel) c2944tll_closed c2944tlr_closed
theorem c2944trl_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944trl.values = true := by
  decide +kernel
theorem c2944trr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944trr.values = true := by
  decide +kernel
theorem c2944tr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2944trl c2944trr (by decide +kernel) c2944trl_closed c2944trr_closed
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2944tl c2944tr (by decide +kernel) c2944tl_closed c2944tr_closed
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 5685283397
noncomputable def c2945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc3e030c33200c0ccc0304cf2
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2945t⟩
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  decide +kernel
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 6197283397
noncomputable def c2946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f03cc3f3f3f8ff2f0fbffe0cc80c10f04ccc00c03f03f30cf2
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2946t⟩
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946t.values = true := by
  decide +kernel
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 6261283397
noncomputable def c2947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc30ffffbc3ef3f80f333c83c10cc8fcc00c0ccc0304ff2
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2947t⟩
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  decide +kernel
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 6325283397
noncomputable def c2948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc833203c8cf20f30fcc00c00cc33300c1
noncomputable def c2948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30c3fffe0ccc0f333fbcfef0f8f3efcf8ffe
noncomputable def c2948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2948tl c2948tr
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2948t⟩
theorem c2948tl_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tl.values = true := by
  decide +kernel
theorem c2948tr_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tr.values = true := by
  decide +kernel
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2948tl c2948tr (by decide +kernel) c2948tl_closed c2948tr_closed
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 7733283397
noncomputable def c2949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc3efcf833200c0ccc0304cf2
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2949t⟩
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  decide +kernel
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 9013291397
noncomputable def c2950tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x10b10e08000006438200015190e08003e6169350000ea8c8040002616201000f986dd240795730dd8000eeaa60d00790330dd83b7aeae60b000000001800001b754600ede801982c000e00260d00000003201
noncomputable def c2950tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x76d730b77000154c2c7c0768330b7701db54c3b68edebaa95c201da04c3b680000130b1f6f57b757298000436ea9e6f560003298003baa369201dbb7552380038003692000e9859a48ede80095c2
noncomputable def c2950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809602702) c2950tl c2950tr
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1986dd5c80194c2db756b980330aa6004c21b73aa90012ea8c0018000), (unpackWindows 4 3 5 0x3b7a03b40038000), c2950t⟩
theorem c2950tl_closed : every (GhostNGram.checkLocal c2950M c2950S 2) c2950tl.values = true := by
  decide +kernel
theorem c2950tr_closed : every (GhostNGram.checkLocal c2950M c2950S 2) c2950tr.values = true := by
  decide +kernel
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 2) c2950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809602702) c2950tl c2950tr (by decide +kernel) c2950tl_closed c2950tr_closed
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 9013299397
noncomputable def c2951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034032030400d30370010c07ccc00c0ccc0007301
noncomputable def c2951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc3efcf830ffcc8cf2f0c83323ccbcf2
noncomputable def c2951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2951tl c2951tr
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2951t⟩
theorem c2951tl_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951tl.values = true := by
  decide +kernel
theorem c2951tr_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951tr.values = true := by
  decide +kernel
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2951tl c2951tr (by decide +kernel) c2951tl_closed c2951tr_closed
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 9013307397
noncomputable def c2952tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3aa3201000098588040038009834000eeaa60d000000032013cb600660b0eddbab982c0000000060000059d51803b7600660b0f2dbab982c
noncomputable def c2952tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3e61669200010b3aa780038003692000eea8da48003a61669200010b10e08076800048e000f9859d24000006438200015190e08076d9d548e
noncomputable def c2952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046571317) c2952tll c2952tlr
noncomputable def c2952trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x768330dda01e40cc3768f2dbab95c201da04c3768076d530dda3b760065708f2d80195c26ed76757298edd80095c23b76eaa5708eddbab95c2
noncomputable def c2952trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x76d730b6f01e55cc2dbc0005530b1f01da0cc2dbc0790330b6f6ed7675739a5b5d9d5ce601e55cc3769bb58000ce696d600033980000130b1f
noncomputable def c2952tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31901027802) c2952trl c2952trr
noncomputable def c2952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1904146910374) c2952tl c2952tr
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xeae400ce6164c2d6756b980330aa6004c21673aa90012ea8c0018000), (unpackWindows 6 3 5 0xf2d9dbb01e403b40038000), c2952t⟩
theorem c2952tll_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952tll.values = true := by
  decide +kernel
theorem c2952tlr_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952tlr.values = true := by
  decide +kernel
theorem c2952tl_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046571317) c2952tll c2952tlr (by decide +kernel) c2952tll_closed c2952tlr_closed
theorem c2952trl_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952trl.values = true := by
  decide +kernel
theorem c2952trr_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952trr.values = true := by
  decide +kernel
theorem c2952tr_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31901027802) c2952trl c2952trr (by decide +kernel) c2952trl_closed c2952trr_closed
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1904146910374) c2952tl c2952tr (by decide +kernel) c2952tl_closed c2952tr_closed
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 9013339397
noncomputable def c2953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8c0df03403200040c100c0cccf33000d
noncomputable def c2953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ff3e0c3cf0f33cbcf20cc8f32fccbc3e
noncomputable def c2953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2953tl c2953tr
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2953t⟩
theorem c2953tl_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953tl.values = true := by
  decide +kernel
theorem c2953tr_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953tr.values = true := by
  decide +kernel
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2953tl c2953tr (by decide +kernel) c2953tl_closed c2953tr_closed
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 9013347397
noncomputable def c2954tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25d4201000f09a5cd000000032010001098c804edcc27772c0000000060000052131803b72005dcb00038009734
noncomputable def c2954tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe9751a480038003692000f098da48076800048e00000190e080004c643820000ea10e08076d21348e
noncomputable def c2954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037912117) c2954tll c2954tlr
noncomputable def c2954trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1da04bb348edc80175ba3b7309dd6e8edc80095ba0000ea42679b958000ba66e57484ee98edcc2695ba
noncomputable def c2954trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1db3bba99c0004d2ea1f01da0bba99db95d213bde01da0bbb348076ceeecd26e560002f78000012ea1f
noncomputable def c2954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31890533586) c2954trl c2954trr
noncomputable def c2954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037911698) c2954tl c2954tr
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x109dc00bddd44ba9484dd484eee05dd34b809742690013098c0018000), (unpackWindows 4 3 5 0x3b7203b40038000), c2954t⟩
theorem c2954tll_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tll.values = true := by
  decide +kernel
theorem c2954tlr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tlr.values = true := by
  decide +kernel
theorem c2954tl_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037912117) c2954tll c2954tlr (by decide +kernel) c2954tll_closed c2954tlr_closed
theorem c2954trl_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954trl.values = true := by
  decide +kernel
theorem c2954trr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954trr.values = true := by
  decide +kernel
theorem c2954tr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31890533586) c2954trl c2954trr (by decide +kernel) c2954trl_closed c2954trr_closed
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037911698) c2954tl c2954tr (by decide +kernel) c2954tl_closed c2954tr_closed
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 9013355397
noncomputable def c2955tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcbf349524f40000064382cbf378524f4003d2549353b7378524f4edcd25493d000149508040000003201000098508072fc801782c00000000600edc801782c000e00260d0003de14935
noncomputable def c2955tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b729851f2b2fca6147ca3b72005d708edc80095c2cbf2002570b2fc80175c26e560002e98003de14692000f4951a48003800369200012a10e08076800048e000e9851a49f958000ba6
noncomputable def c2955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69747586) c2955tll c2955tlr
noncomputable def c2955trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1db2a4b349b97ca92cd26e5f0a4b349f9782f0cd201db0a4b349f97c292cd201da0bc3349b978130cd27e5e04c334b2fcd2547cacbf37851f28edcd2547ca01da04c3349b9782f0cd2
noncomputable def c2955trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6e5f2a4a99df97ca92a677e5f0a4a99c076c292a676e5f0a4a99c076ca92a676e5e0bc299c0004a92a1f01da0bc299c0000130a1f6e560002f79f958000bde00010a4a87df9782f0a67
noncomputable def c2955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171049946322) c2955trl c2955trr
noncomputable def c2955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021361342410) c2955tl c2955tr
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x5e92a5e144c292a4a14902f0026000240018000), (unpackWindows 7 3 5 0x197e4edcbf2f6e5e03b40038000), c2955t⟩
theorem c2955tll_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955tll.values = true := by
  decide +kernel
theorem c2955tlr_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955tlr.values = true := by
  decide +kernel
theorem c2955tl_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69747586) c2955tll c2955tlr (by decide +kernel) c2955tll_closed c2955tlr_closed
theorem c2955trl_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955trl.values = true := by
  decide +kernel
theorem c2955trr_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955trr.values = true := by
  decide +kernel
theorem c2955tr_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171049946322) c2955trl c2955trr (by decide +kernel) c2955trl_closed c2955trr_closed
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021361342410) c2955tl c2955tr (by decide +kernel) c2955tl_closed c2955tr_closed
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 9013371397
noncomputable def c2956tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf030f3000c0c30f0c3f30
noncomputable def c2956tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f40c13333ccc000403d
noncomputable def c2956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2956tll c2956tlr
noncomputable def c2956trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8f32fccbc32f3f403230c8332
noncomputable def c2956trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0ff0fbf3e003fc0f
noncomputable def c2956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2956trl c2956trr
noncomputable def c2956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2956tl c2956tr
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2956t⟩
theorem c2956tll_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tll.values = true := by
  decide +kernel
theorem c2956tlr_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tlr.values = true := by
  decide +kernel
theorem c2956tl_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2956tll c2956tlr (by decide +kernel) c2956tll_closed c2956tlr_closed
theorem c2956trl_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956trl.values = true := by
  decide +kernel
theorem c2956trr_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956trr.values = true := by
  decide +kernel
theorem c2956tr_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2956trl c2956trr (by decide +kernel) c2956trl_closed c2956trr_closed
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2956tl c2956tr (by decide +kernel) c2956tl_closed c2956tr_closed
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
noncomputable def c2957M : Machine 4 := unpackMachine4 9013387397
noncomputable def c2957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8c3df0f403200040c100c0cccf33003d
noncomputable def c2957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ff3e0c3cf0f33cbcf20cc8f32fccbc3e
noncomputable def c2957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2957tl c2957tr
noncomputable def c2957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2957t⟩
theorem c2957tl_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957tl.values = true := by
  decide +kernel
theorem c2957tr_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957tr.values = true := by
  decide +kernel
theorem c2957t_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2957tl c2957tr (by decide +kernel) c2957tl_closed c2957tr_closed
noncomputable def c2957 : VerifiedNonhalting4 := ⟨c2957M,
  GhostNGram.check_neverHalts c2957M c2957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2957t_closed)⟩
noncomputable def c2958M : Machine 4 := unpackMachine4 9013419397
noncomputable def c2958tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040010304fcc00c0cccf333fcc
noncomputable def c2958tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfd30f7c3d03f7cfd
noncomputable def c2958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2958tll c2958tlr
noncomputable def c2958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3fcfef0fbf3efff8ff233cbcf23cc8c32f0c8332fccbff2
noncomputable def c2958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2958tl c2958tr
noncomputable def c2958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2958t⟩
theorem c2958tll_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958tll.values = true := by
  decide +kernel
theorem c2958tlr_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958tlr.values = true := by
  decide +kernel
theorem c2958tl_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2958tll c2958tlr (by decide +kernel) c2958tll_closed c2958tlr_closed
theorem c2958tr_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958tr.values = true := by
  decide +kernel
theorem c2958t_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2958tl c2958tr (by decide +kernel) c2958tl_closed c2958tr_closed
noncomputable def c2958 : VerifiedNonhalting4 := ⟨c2958M,
  GhostNGram.check_neverHalts c2958M c2958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2958t_closed)⟩
noncomputable def c2959M : Machine 4 := unpackMachine4 9013427397
noncomputable def c2959tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25d4201000f19a5cd000000032010001198c804edcc67772c0000000060000052331803b72005dcb00038009734
noncomputable def c2959tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe9751a480038003692000f198da48076800048e00000190e080004c643820000ea10e08076d23348e
noncomputable def c2959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037912245) c2959tll c2959tlr
noncomputable def c2959trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1da04bb348edc80175ba3b7319dd6e8edc80095ba0000ea46679b958000ba66e5748cee98edcc6695ba
noncomputable def c2959trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1db3bba99c0004d2ea1f01da0bba99db95d233bde01da0bbb348076ceeecd26e560002f78000012ea1f
noncomputable def c2959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31890533586) c2959trl c2959trr
noncomputable def c2959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037911698) c2959tl c2959tr
noncomputable def c2959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x119dc00bddd44ba948cdd48ceee05dd34b809746690013198c0018000), (unpackWindows 4 3 5 0x3b7203b40038000), c2959t⟩
theorem c2959tll_closed : every (GhostNGram.checkLocal c2959M c2959S 2) c2959tll.values = true := by
  decide +kernel
theorem c2959tlr_closed : every (GhostNGram.checkLocal c2959M c2959S 2) c2959tlr.values = true := by
  decide +kernel
theorem c2959tl_closed : every (GhostNGram.checkLocal c2959M c2959S 2) c2959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037912245) c2959tll c2959tlr (by decide +kernel) c2959tll_closed c2959tlr_closed
theorem c2959trl_closed : every (GhostNGram.checkLocal c2959M c2959S 2) c2959trl.values = true := by
  decide +kernel
theorem c2959trr_closed : every (GhostNGram.checkLocal c2959M c2959S 2) c2959trr.values = true := by
  decide +kernel
theorem c2959tr_closed : every (GhostNGram.checkLocal c2959M c2959S 2) c2959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31890533586) c2959trl c2959trr (by decide +kernel) c2959trl_closed c2959trr_closed
theorem c2959t_closed : every (GhostNGram.checkLocal c2959M c2959S 2) c2959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037911698) c2959tl c2959tr (by decide +kernel) c2959tl_closed c2959tr_closed
noncomputable def c2959 : VerifiedNonhalting4 := ⟨c2959M,
  GhostNGram.check_neverHalts c2959M c2959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2959t_closed)⟩
noncomputable def c2960M : Machine 4 := unpackMachine4 10293283397
noncomputable def c2960tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc830f20ccc80c3200cc80f320030433cc3cf3030cc000c000f03c33003c1
noncomputable def c2960tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f0fc3c030f3c3fbf0fe0cc3c0c3e3f0f8f03e0cfc8f3f2fc0fbfc3e
noncomputable def c2960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2960tl c2960tr
noncomputable def c2960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2960t⟩
theorem c2960tl_closed : every (GhostNGram.checkLocal c2960M c2960S 2) c2960tl.values = true := by
  decide +kernel
theorem c2960tr_closed : every (GhostNGram.checkLocal c2960M c2960S 2) c2960tr.values = true := by
  decide +kernel
theorem c2960t_closed : every (GhostNGram.checkLocal c2960M c2960S 2) c2960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2960tl c2960tr (by decide +kernel) c2960tl_closed c2960tr_closed
noncomputable def c2960 : VerifiedNonhalting4 := ⟨c2960M,
  GhostNGram.check_neverHalts c2960M c2960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2960t_closed)⟩
noncomputable def c2961M : Machine 4 := unpackMachine4 11637283397
noncomputable def c2961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc3efcf8003030433200c03303330cf2
noncomputable def c2961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2961t⟩
theorem c2961t_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961t.values = true := by
  decide +kernel
noncomputable def c2961 : VerifiedNonhalting4 := ⟨c2961M,
  GhostNGram.check_neverHalts c2961M c2961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2961t_closed)⟩
noncomputable def c2962M : Machine 4 := unpackMachine4 11957283397
noncomputable def c2962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff0fbf3e000c33200c0ccc0304cf2
noncomputable def c2962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2962t⟩
theorem c2962t_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962t.values = true := by
  decide +kernel
noncomputable def c2962 : VerifiedNonhalting4 := ⟨c2962M,
  GhostNGram.check_neverHalts c2962M c2962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2962t_closed)⟩
noncomputable def c2963M : Machine 4 := unpackMachine4 12021283397
noncomputable def c2963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fcc8c32f0c833200040c100c0cccf330032
noncomputable def c2963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f000c00ff3cbc3efcf8c0f
noncomputable def c2963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2963tl c2963tr
noncomputable def c2963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2963t⟩
theorem c2963tl_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963tl.values = true := by
  decide +kernel
theorem c2963tr_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963tr.values = true := by
  decide +kernel
theorem c2963t_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2963tl c2963tr (by decide +kernel) c2963tl_closed c2963tr_closed
noncomputable def c2963 : VerifiedNonhalting4 := ⟨c2963M,
  GhostNGram.check_neverHalts c2963M c2963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2963t_closed)⟩
noncomputable def c2964M : Machine 4 := unpackMachine4 12085283397
noncomputable def c2964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccbc320cc8f32030403200c0cccf330c32
noncomputable def c2964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f000c00ff3cbc3efcf8c0f
noncomputable def c2964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2964tl c2964tr
noncomputable def c2964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2964t⟩
theorem c2964tl_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tl.values = true := by
  decide +kernel
theorem c2964tr_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tr.values = true := by
  decide +kernel
theorem c2964t_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2964tl c2964tr (by decide +kernel) c2964tl_closed c2964tr_closed
noncomputable def c2964 : VerifiedNonhalting4 := ⟨c2964M,
  GhostNGram.check_neverHalts c2964M c2964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2964t_closed)⟩
noncomputable def c2965M : Machine 4 := unpackMachine4 12341283397
noncomputable def c2965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323c040c10f04fcc00c00f03330c01
noncomputable def c2965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fffe00cff3e3fc803ef0fbcfe
noncomputable def c2965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2965tl c2965tr
noncomputable def c2965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2965t⟩
theorem c2965tl_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965tl.values = true := by
  decide +kernel
theorem c2965tr_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965tr.values = true := by
  decide +kernel
theorem c2965t_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2965tl c2965tr (by decide +kernel) c2965tl_closed c2965tr_closed
noncomputable def c2965 : VerifiedNonhalting4 := ⟨c2965M,
  GhostNGram.check_neverHalts c2965M c2965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2965t_closed)⟩
noncomputable def c2966M : Machine 4 := unpackMachine4 12597283397
noncomputable def c2966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffff8033fcf8ff2f0fbcfe0cc80c10f04ccc00c00f03f30cf2
noncomputable def c2966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2966t⟩
theorem c2966t_closed : every (GhostNGram.checkLocal c2966M c2966S 1) c2966t.values = true := by
  decide +kernel
noncomputable def c2966 : VerifiedNonhalting4 := ⟨c2966M,
  GhostNGram.check_neverHalts c2966M c2966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2966t_closed)⟩
noncomputable def c2967M : Machine 4 := unpackMachine4 12661283397
noncomputable def c2967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff0fbf3e00cc33200c0ccc0304cf2
noncomputable def c2967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2967t⟩
theorem c2967t_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967t.values = true := by
  decide +kernel
noncomputable def c2967 : VerifiedNonhalting4 := ⟨c2967M,
  GhostNGram.check_neverHalts c2967M c2967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2967t_closed)⟩
noncomputable def c2968M : Machine 4 := unpackMachine4 12725283397
noncomputable def c2968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30ffcfbc3e3cf803333c833203c8ccc00c00cc0304c3e
noncomputable def c2968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2968t⟩
theorem c2968t_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968t.values = true := by
  decide +kernel
noncomputable def c2968 : VerifiedNonhalting4 := ⟨c2968M,
  GhostNGram.check_neverHalts c2968M c2968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2968t_closed)⟩
noncomputable def c2969M : Machine 4 := unpackMachine4 14133299397
noncomputable def c2969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdcf34fcdc33400d03343cd0307ccc0007cf000c0cf033330c1
noncomputable def c2969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cffcf2f0fb33ffccb3323ccbc32c0c8c320cc8cf2
noncomputable def c2969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2969tl c2969tr
noncomputable def c2969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2969t⟩
theorem c2969tl_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969tl.values = true := by
  decide +kernel
theorem c2969tr_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969tr.values = true := by
  decide +kernel
theorem c2969t_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2969tl c2969tr (by decide +kernel) c2969tl_closed c2969tr_closed
noncomputable def c2969 : VerifiedNonhalting4 := ⟨c2969M,
  GhostNGram.check_neverHalts c2969M c2969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2969t_closed)⟩
noncomputable def c2970M : Machine 4 := unpackMachine4 14133307397
noncomputable def c2970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3f300c10f04ff000c0cf00fc0ccc
noncomputable def c2970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3fefff80fe33c8ff2f0fbcfe
noncomputable def c2970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2970tl c2970tr
noncomputable def c2970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2970t⟩
theorem c2970tl_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970tl.values = true := by
  decide +kernel
theorem c2970tr_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970tr.values = true := by
  decide +kernel
theorem c2970t_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2970tl c2970tr (by decide +kernel) c2970tl_closed c2970tr_closed
noncomputable def c2970 : VerifiedNonhalting4 := ⟨c2970M,
  GhostNGram.check_neverHalts c2970M c2970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2970t_closed)⟩
noncomputable def c2971M : Machine 4 := unpackMachine4 14133315397
noncomputable def c2971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc0fff0f833233c803f0334ccc0304cf000c0c3030303cd
noncomputable def c2971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2971t⟩
theorem c2971t_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971t.values = true := by
  decide +kernel
noncomputable def c2971 : VerifiedNonhalting4 := ⟨c2971M,
  GhostNGram.check_neverHalts c2971M c2971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2971t_closed)⟩
noncomputable def c2972M : Machine 4 := unpackMachine4 14133331397
noncomputable def c2972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffcfefffbc3e33c8ff2fcf83cd3f300c13fc00300cc0cf03330332
noncomputable def c2972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2972t⟩
theorem c2972t_closed : every (GhostNGram.checkLocal c2972M c2972S 1) c2972t.values = true := by
  decide +kernel
noncomputable def c2972 : VerifiedNonhalting4 := ⟨c2972M,
  GhostNGram.check_neverHalts c2972M c2972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2972t_closed)⟩
noncomputable def c2973M : Machine 4 := unpackMachine4 14133339397
noncomputable def c2973tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30ff000c0cf0f3c3ff0
noncomputable def c2973tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0c34f0dfc34c0d0c040c10037c0d
noncomputable def c2973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c2973tll c2973tlr
noncomputable def c2973trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf23ccbf3233cbc32ff3403230c8332
noncomputable def c2973trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcfeffcbc3efcfbffe
noncomputable def c2973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2973trl c2973trr
noncomputable def c2973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2973tl c2973tr
noncomputable def c2973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2973t⟩
theorem c2973tll_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973tll.values = true := by
  decide +kernel
theorem c2973tlr_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973tlr.values = true := by
  decide +kernel
theorem c2973tl_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c2973tll c2973tlr (by decide +kernel) c2973tll_closed c2973tlr_closed
theorem c2973trl_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973trl.values = true := by
  decide +kernel
theorem c2973trr_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973trr.values = true := by
  decide +kernel
theorem c2973tr_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2973trl c2973trr (by decide +kernel) c2973trl_closed c2973trr_closed
theorem c2973t_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2973tl c2973tr (by decide +kernel) c2973tl_closed c2973tr_closed
noncomputable def c2973 : VerifiedNonhalting4 := ⟨c2973M,
  GhostNGram.check_neverHalts c2973M c2973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2973t_closed)⟩
noncomputable def c2974M : Machine 4 := unpackMachine4 14133347397
noncomputable def c2974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff833ff0f8cf23fcbcfe0f34fcc0304ff000c0cf03330332
noncomputable def c2974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2974t⟩
theorem c2974t_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974t.values = true := by
  decide +kernel
noncomputable def c2974 : VerifiedNonhalting4 := ⟨c2974M,
  GhostNGram.check_neverHalts c2974M c2974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2974t_closed)⟩
noncomputable def c2975M : Machine 4 := unpackMachine4 14133371397
noncomputable def c2975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0cc8cf2f0f80c100c0cf033303fd
noncomputable def c2975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2975t⟩
theorem c2975t_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975t.values = true := by
  decide +kernel
noncomputable def c2975 : VerifiedNonhalting4 := ⟨c2975M,
  GhostNGram.check_neverHalts c2975M c2975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2975t_closed)⟩
noncomputable def c2976M : Machine 4 := unpackMachine4 14133379397
noncomputable def c2976t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f8033f00ff403320c3c800c13c0f430cc000c030f0fc00430fd
noncomputable def c2976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2976t⟩
theorem c2976t_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976t.values = true := by
  decide +kernel
noncomputable def c2976 : VerifiedNonhalting4 := ⟨c2976M,
  GhostNGram.check_neverHalts c2976M c2976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2976t_closed)⟩
noncomputable def c2977M : Machine 4 := unpackMachine4 14133395397
noncomputable def c2977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7ccc0304cfdf3c3c0c00c3c3033c0ccc
noncomputable def c2977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc33f3cfff3ff0f8c3ffff433233cbc3f
noncomputable def c2977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2977tl c2977tr
noncomputable def c2977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2977t⟩
theorem c2977tl_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977tl.values = true := by
  decide +kernel
theorem c2977tr_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977tr.values = true := by
  decide +kernel
theorem c2977t_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2977tl c2977tr (by decide +kernel) c2977tl_closed c2977tr_closed
noncomputable def c2977 : VerifiedNonhalting4 := ⟨c2977M,
  GhostNGram.check_neverHalts c2977M c2977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2977t_closed)⟩
noncomputable def c2978M : Machine 4 := unpackMachine4 14133411397
noncomputable def c2978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffcfefff8ff20cc8cf2f0f83c13f300c13fc003033c03f033303fd
noncomputable def c2978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2978t⟩
theorem c2978t_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978t.values = true := by
  decide +kernel
noncomputable def c2978 : VerifiedNonhalting4 := ⟨c2978M,
  GhostNGram.check_neverHalts c2978M c2978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2978t_closed)⟩
noncomputable def c2979M : Machine 4 := unpackMachine4 14133419397
noncomputable def c2979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff3fbffe3fc833233cbc3e0f04fcc0304ff000c0cf033303fd
noncomputable def c2979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2979t⟩
theorem c2979t_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979t.values = true := by
  decide +kernel
noncomputable def c2979 : VerifiedNonhalting4 := ⟨c2979M,
  GhostNGram.check_neverHalts c2979M c2979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2979t_closed)⟩
noncomputable def c2980M : Machine 4 := unpackMachine4 15413283397
noncomputable def c2980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f04cc10f04fcc00c00f033300c1
noncomputable def c2980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffcfefff833e33c8ff2f0fbf3e
noncomputable def c2980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2980tl c2980tr
noncomputable def c2980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2980t⟩
theorem c2980tl_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tl.values = true := by
  decide +kernel
theorem c2980tr_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tr.values = true := by
  decide +kernel
theorem c2980t_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2980tl c2980tr (by decide +kernel) c2980tl_closed c2980tr_closed
noncomputable def c2980 : VerifiedNonhalting4 := ⟨c2980M,
  GhostNGram.check_neverHalts c2980M c2980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2980t_closed)⟩
noncomputable def c2981M : Machine 4 := unpackMachine4 16693283397
noncomputable def c2981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33f33cbc3e03040303330332
noncomputable def c2981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2981t⟩
theorem c2981t_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981t.values = true := by
  decide +kernel
noncomputable def c2981 : VerifiedNonhalting4 := ⟨c2981M,
  GhostNGram.check_neverHalts c2981M c2981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2981t_closed)⟩
noncomputable def c2982M : Machine 4 := unpackMachine4 18037283397
noncomputable def c2982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x304cc1cf330cc3330fccc0330f0cfc333000c303003c330c
noncomputable def c2982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c33f3c0fffe300ccc3fcfbc3e0cf8cf23f043323fcbcfe
noncomputable def c2982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2982tl c2982tr
noncomputable def c2982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2982t⟩
theorem c2982tl_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tl.values = true := by
  decide +kernel
theorem c2982tr_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tr.values = true := by
  decide +kernel
theorem c2982t_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2982tl c2982tr (by decide +kernel) c2982tl_closed c2982tr_closed
noncomputable def c2982 : VerifiedNonhalting4 := ⟨c2982M,
  GhostNGram.check_neverHalts c2982M c2982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2982t_closed)⟩
noncomputable def c2983M : Machine 4 := unpackMachine4 18357283397
noncomputable def c2983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc30cffc3efcf8003030433200c030c3330cf2
noncomputable def c2983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2983t⟩
theorem c2983t_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983t.values = true := by
  decide +kernel
noncomputable def c2983 : VerifiedNonhalting4 := ⟨c2983M,
  GhostNGram.check_neverHalts c2983M c2983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2983t_closed)⟩
noncomputable def c2984M : Machine 4 := unpackMachine4 18485283397
noncomputable def c2984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83c10cc8fcc00c00f033300c1
noncomputable def c2984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc33f0fcfef0f833efcfbffe
noncomputable def c2984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2984tl c2984tr
noncomputable def c2984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2984t⟩
theorem c2984tl_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tl.values = true := by
  decide +kernel
theorem c2984tr_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tr.values = true := by
  decide +kernel
theorem c2984t_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2984tl c2984tr (by decide +kernel) c2984tl_closed c2984tr_closed
noncomputable def c2984 : VerifiedNonhalting4 := ⟨c2984M,
  GhostNGram.check_neverHalts c2984M c2984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2984t_closed)⟩
noncomputable def c2985M : Machine 4 := unpackMachine4 18997283397
noncomputable def c2985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203043c10cc83cc00c00f03330fcc
noncomputable def c2985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf33fcfffef0fbf3ef3f8333
noncomputable def c2985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2985tl c2985tr
noncomputable def c2985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2985t⟩
theorem c2985tl_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tl.values = true := by
  decide +kernel
theorem c2985tr_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tr.values = true := by
  decide +kernel
theorem c2985t_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2985tl c2985tr (by decide +kernel) c2985tl_closed c2985tr_closed
noncomputable def c2985 : VerifiedNonhalting4 := ⟨c2985M,
  GhostNGram.check_neverHalts c2985M c2985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2985t_closed)⟩
noncomputable def c2986M : Machine 4 := unpackMachine4 19125283397
noncomputable def c2986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccf33fcc3fef0fbcfefff8cf20f043323f300300fc0ccc0304ff2
noncomputable def c2986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2986t⟩
theorem c2986t_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986t.values = true := by
  decide +kernel
noncomputable def c2986 : VerifiedNonhalting4 := ⟨c2986M,
  GhostNGram.check_neverHalts c2986M c2986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2986t_closed)⟩
noncomputable def c2987M : Machine 4 := unpackMachine4 20533283397
noncomputable def c2987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff833ffcf8ff2f0fbcfe0cc80c10f04ccc00c00f03f30cf2
noncomputable def c2987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2987t⟩
theorem c2987t_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987t.values = true := by
  decide +kernel
noncomputable def c2987 : VerifiedNonhalting4 := ⟨c2987M,
  GhostNGram.check_neverHalts c2987M c2987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2987t_closed)⟩
noncomputable def c2988M : Machine 4 := unpackMachine4 21813283397
noncomputable def c2988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffc3efcf833200c0ccc0304cf2
noncomputable def c2988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2988t⟩
theorem c2988t_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988t.values = true := by
  decide +kernel
noncomputable def c2988 : VerifiedNonhalting4 := ⟨c2988M,
  GhostNGram.check_neverHalts c2988M c2988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2988t_closed)⟩
noncomputable def c2989M : Machine 4 := unpackMachine4 23157283397
noncomputable def c2989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80c10f043320330ccc00c00f00fc0fcc
noncomputable def c2989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3fbffe0c0cf3e3fc8c3ef0fbf3e
noncomputable def c2989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2989tl c2989tr
noncomputable def c2989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2989t⟩
theorem c2989tl_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tl.values = true := by
  decide +kernel
theorem c2989tr_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tr.values = true := by
  decide +kernel
theorem c2989t_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2989tl c2989tr (by decide +kernel) c2989tl_closed c2989tr_closed
noncomputable def c2989 : VerifiedNonhalting4 := ⟨c2989M,
  GhostNGram.check_neverHalts c2989M c2989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2989t_closed)⟩
noncomputable def c2990M : Machine 4 := unpackMachine4 23221283397
noncomputable def c2990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030cfcf3e30fbc3efcf833203c8ccc00c00cc0304cf2
noncomputable def c2990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2990t⟩
theorem c2990t_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990t.values = true := by
  decide +kernel
noncomputable def c2990 : VerifiedNonhalting4 := ⟨c2990M,
  GhostNGram.check_neverHalts c2990M c2990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2990t_closed)⟩
noncomputable def c2991M : Machine 4 := unpackMachine4 23285283397
noncomputable def c2991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030cfcf3e30fbc3efcf833203c8ccc00c00cc0304cf2
noncomputable def c2991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2991t⟩
theorem c2991t_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991t.values = true := by
  decide +kernel
noncomputable def c2991 : VerifiedNonhalting4 := ⟨c2991M,
  GhostNGram.check_neverHalts c2991M c2991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2991t_closed)⟩
noncomputable def c2992M : Machine 4 := unpackMachine4 23349283397
noncomputable def c2992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03ffcfbc3e3cf830333c833203c8ccc00c00cc0304c3e
noncomputable def c2992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2992t⟩
theorem c2992t_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992t.values = true := by
  decide +kernel
noncomputable def c2992 : VerifiedNonhalting4 := ⟨c2992M,
  GhostNGram.check_neverHalts c2992M c2992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2992t_closed)⟩
noncomputable def c2993M : Machine 4 := unpackMachine4 23477283397
noncomputable def c2993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030cfcf3e30fbc3efcf833203c8ccc00c00cc0304cf2
noncomputable def c2993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2993t⟩
theorem c2993t_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993t.values = true := by
  decide +kernel
noncomputable def c2993 : VerifiedNonhalting4 := ⟨c2993M,
  GhostNGram.check_neverHalts c2993M c2993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2993t_closed)⟩
noncomputable def c2994M : Machine 4 := unpackMachine4 23541283397
noncomputable def c2994tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c03f00333ccc
noncomputable def c2994tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc83323cc8c3203043c100cbc32
noncomputable def c2994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c2994tll c2994tlr
noncomputable def c2994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffffe33fbcfe0c0ff3ef0f8f3effc8cf2f3c8ff230f80fe
noncomputable def c2994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2994tl c2994tr
noncomputable def c2994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2994t⟩
theorem c2994tll_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tll.values = true := by
  decide +kernel
theorem c2994tlr_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tlr.values = true := by
  decide +kernel
theorem c2994tl_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c2994tll c2994tlr (by decide +kernel) c2994tll_closed c2994tlr_closed
theorem c2994tr_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tr.values = true := by
  decide +kernel
theorem c2994t_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2994tl c2994tr (by decide +kernel) c2994tl_closed c2994tr_closed
noncomputable def c2994 : VerifiedNonhalting4 := ⟨c2994M,
  GhostNGram.check_neverHalts c2994M c2994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2994t_closed)⟩
noncomputable def c2995M : Machine 4 := unpackMachine4 23605283397
noncomputable def c2995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc83323cc8c320f04032f0cbfcc0f30fcc33300300fc00ccf3300c1
noncomputable def c2995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffffe33fbcfe0c0ff3ef0f8f3effc8cf2f3c8ff230f80fe
noncomputable def c2995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2995tl c2995tr
noncomputable def c2995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2995t⟩
theorem c2995tl_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995tl.values = true := by
  decide +kernel
theorem c2995tr_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995tr.values = true := by
  decide +kernel
theorem c2995t_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2995tl c2995tr (by decide +kernel) c2995tl_closed c2995tr_closed
noncomputable def c2995 : VerifiedNonhalting4 := ⟨c2995M,
  GhostNGram.check_neverHalts c2995M c2995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2995t_closed)⟩
noncomputable def c2996M : Machine 4 := unpackMachine4 23669283397
noncomputable def c2996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c33ffcfbc3e3cf800333c833203c8ccc00c00cc0304c3e
noncomputable def c2996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2996t⟩
theorem c2996t_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996t.values = true := by
  decide +kernel
noncomputable def c2996 : VerifiedNonhalting4 := ⟨c2996M,
  GhostNGram.check_neverHalts c2996M c2996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2996t_closed)⟩
noncomputable def c2997M : Machine 4 := unpackMachine4 23861283397
noncomputable def c2997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33203c8cc10f04fc13330fcc00c00f003300c1
noncomputable def c2997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcfefff83330cf8f3e3fc8c3ef0fbf3e
noncomputable def c2997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2997tl c2997tr
noncomputable def c2997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2997t⟩
theorem c2997tl_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tl.values = true := by
  decide +kernel
theorem c2997tr_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tr.values = true := by
  decide +kernel
theorem c2997t_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2997tl c2997tr (by decide +kernel) c2997tl_closed c2997tr_closed
noncomputable def c2997 : VerifiedNonhalting4 := ⟨c2997M,
  GhostNGram.check_neverHalts c2997M c2997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2997t_closed)⟩
noncomputable def c2998M : Machine 4 := unpackMachine4 23925283397
noncomputable def c2998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfcf3e30fbc3efcf833203c8ccc00c00cc0304cf2
noncomputable def c2998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2998t⟩
theorem c2998t_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998t.values = true := by
  decide +kernel
noncomputable def c2998 : VerifiedNonhalting4 := ⟨c2998M,
  GhostNGram.check_neverHalts c2998M c2998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2998t_closed)⟩
noncomputable def c2999M : Machine 4 := unpackMachine4 23989283397
noncomputable def c2999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e3cf8ff203c8cf230f8fcc0304ccc00c00cc0f30332
noncomputable def c2999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fc33ffcfc33333ccffe33fbcfefff8ff3
noncomputable def c2999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2999tl c2999tr
noncomputable def c2999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2999t⟩
theorem c2999tl_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999tl.values = true := by
  decide +kernel
theorem c2999tr_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999tr.values = true := by
  decide +kernel
theorem c2999t_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2999tl c2999tr (by decide +kernel) c2999tl_closed c2999tr_closed
noncomputable def c2999 : VerifiedNonhalting4 := ⟨c2999M,
  GhostNGram.check_neverHalts c2999M c2999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2999t_closed)⟩
noncomputable def c3000M : Machine 4 := unpackMachine4 24117283397
noncomputable def c3000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203043c10cc8ccc00c00f00330fcc
noncomputable def c3000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3fbffe0cccf3e3fc8c3ef0fbf3e
noncomputable def c3000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3000tl c3000tr
noncomputable def c3000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3000t⟩
theorem c3000tl_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000tl.values = true := by
  decide +kernel
theorem c3000tr_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000tr.values = true := by
  decide +kernel
theorem c3000t_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3000tl c3000tr (by decide +kernel) c3000tl_closed c3000tr_closed
noncomputable def c3000 : VerifiedNonhalting4 := ⟨c3000M,
  GhostNGram.check_neverHalts c3000M c3000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3000t_closed)⟩
noncomputable def c3001M : Machine 4 := unpackMachine4 24181283397
noncomputable def c3001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfcf3e30fbc3efcf833203c8ccc00c00cc0304cf2
noncomputable def c3001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3001t⟩
theorem c3001t_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001t.values = true := by
  decide +kernel
noncomputable def c3001 : VerifiedNonhalting4 := ⟨c3001M,
  GhostNGram.check_neverHalts c3001M c3001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3001t_closed)⟩
noncomputable def c3002M : Machine 4 := unpackMachine4 24245283397
noncomputable def c3002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfcf3e30fbc3efcf833203c8ccc00c00cc0304cf2
noncomputable def c3002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3002t⟩
theorem c3002t_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002t.values = true := by
  decide +kernel
noncomputable def c3002 : VerifiedNonhalting4 := ⟨c3002M,
  GhostNGram.check_neverHalts c3002M c3002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3002t_closed)⟩
noncomputable def c3003M : Machine 4 := unpackMachine4 24309283397
noncomputable def c3003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20cc80f233c8fcc00c00cc33300c1
noncomputable def c3003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0ccc0f30fcfcfef0f8f3efcfbffe
noncomputable def c3003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3003tl c3003tr
noncomputable def c3003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3003t⟩
theorem c3003tl_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003tl.values = true := by
  decide +kernel
theorem c3003tr_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003tr.values = true := by
  decide +kernel
theorem c3003t_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3003tl c3003tr (by decide +kernel) c3003tl_closed c3003tr_closed
noncomputable def c3003 : VerifiedNonhalting4 := ⟨c3003M,
  GhostNGram.check_neverHalts c3003M c3003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3003t_closed)⟩
noncomputable def c3004M : Machine 4 := unpackMachine4 24437283397
noncomputable def c3004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30cfff3e33cbc3e000cccc030400c00c03300c30332
noncomputable def c3004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3004t⟩
theorem c3004t_closed : every (GhostNGram.checkLocal c3004M c3004S 1) c3004t.values = true := by
  decide +kernel
noncomputable def c3004 : VerifiedNonhalting4 := ⟨c3004M,
  GhostNGram.check_neverHalts c3004M c3004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3004t_closed)⟩
noncomputable def c3005M : Machine 4 := unpackMachine4 24565283397
noncomputable def c3005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83c10cc8fcc00c00f033300c1
noncomputable def c3005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffffe030ff3e00fbc3e0cfbcfe
noncomputable def c3005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3005tl c3005tr
noncomputable def c3005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3005t⟩
theorem c3005tl_closed : every (GhostNGram.checkLocal c3005M c3005S 1) c3005tl.values = true := by
  decide +kernel
theorem c3005tr_closed : every (GhostNGram.checkLocal c3005M c3005S 1) c3005tr.values = true := by
  decide +kernel
theorem c3005t_closed : every (GhostNGram.checkLocal c3005M c3005S 1) c3005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3005tl c3005tr (by decide +kernel) c3005tl_closed c3005tr_closed
noncomputable def c3005 : VerifiedNonhalting4 := ⟨c3005M,
  GhostNGram.check_neverHalts c3005M c3005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3005t_closed)⟩
noncomputable def c3006M : Machine 4 := unpackMachine4 24757283397
noncomputable def c3006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc3efcf80c3030433200c03303330cf2
noncomputable def c3006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3006t⟩
theorem c3006t_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006t.values = true := by
  decide +kernel
noncomputable def c3006 : VerifiedNonhalting4 := ⟨c3006M,
  GhostNGram.check_neverHalts c3006M c3006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3006t_closed)⟩
noncomputable def c3007M : Machine 4 := unpackMachine4 24821283397
noncomputable def c3007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc8cf2f3c8f32f0c8332fcc80320c040c13f300303333cccff30c32
noncomputable def c3007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfc0c30f0fcfef0fbf3efff8f3f
noncomputable def c3007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3007tl c3007tr
noncomputable def c3007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3007t⟩
theorem c3007tl_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007tl.values = true := by
  decide +kernel
theorem c3007tr_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007tr.values = true := by
  decide +kernel
theorem c3007t_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3007tl c3007tr (by decide +kernel) c3007tl_closed c3007tr_closed
noncomputable def c3007 : VerifiedNonhalting4 := ⟨c3007M,
  GhostNGram.check_neverHalts c3007M c3007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3007t_closed)⟩
noncomputable def c3008M : Machine 4 := unpackMachine4 24885283397
noncomputable def c3008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0fbf3e030c33200c0ccc0304cf2
noncomputable def c3008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3008t⟩
theorem c3008t_closed : every (GhostNGram.checkLocal c3008M c3008S 1) c3008t.values = true := by
  decide +kernel
noncomputable def c3008 : VerifiedNonhalting4 := ⟨c3008M,
  GhostNGram.check_neverHalts c3008M c3008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3008t_closed)⟩
noncomputable def c3009M : Machine 4 := unpackMachine4 25077283397
noncomputable def c3009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33ff0fbf3e03cc0c10cc8f0c00c0c0c3330cf2
noncomputable def c3009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3009t⟩
theorem c3009t_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009t.values = true := by
  decide +kernel
noncomputable def c3009 : VerifiedNonhalting4 := ⟨c3009M,
  GhostNGram.check_neverHalts c3009M c3009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3009t_closed)⟩
noncomputable def c3010M : Machine 4 := unpackMachine4 25397283397
noncomputable def c3010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffff80f3fcf8ff2f0fbcfe0cc80c10f04ccc00c03f03f30cf2
noncomputable def c3010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3010t⟩
theorem c3010t_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010t.values = true := by
  decide +kernel
noncomputable def c3010 : VerifiedNonhalting4 := ⟨c3010M,
  GhostNGram.check_neverHalts c3010M c3010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3010t_closed)⟩
noncomputable def c3011M : Machine 4 := unpackMachine4 25461283397
noncomputable def c3011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc33ff3fbc3efcfbffe33c83c10cc8fcc00c0ccc0304ff2
noncomputable def c3011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3011t⟩
theorem c3011t_closed : every (GhostNGram.checkLocal c3011M c3011S 1) c3011t.values = true := by
  decide +kernel
noncomputable def c3011 : VerifiedNonhalting4 := ⟨c3011M,
  GhostNGram.check_neverHalts c3011M c3011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3011t_closed)⟩
noncomputable def c3012M : Machine 4 := unpackMachine4 25525283397
noncomputable def c3012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc833203c8cf20f30fcc00c00cc33300c1
noncomputable def c3012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffffe0ccc0f333fbcfef0f8f3efcf8ffe
noncomputable def c3012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3012tl c3012tr
noncomputable def c3012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3012t⟩
theorem c3012tl_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012tl.values = true := by
  decide +kernel
theorem c3012tr_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012tr.values = true := by
  decide +kernel
theorem c3012t_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3012tl c3012tr (by decide +kernel) c3012tl_closed c3012tr_closed
noncomputable def c3012 : VerifiedNonhalting4 := ⟨c3012M,
  GhostNGram.check_neverHalts c3012M c3012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3012t_closed)⟩
noncomputable def c3013M : Machine 4 := unpackMachine4 2613315437
noncomputable def c3013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd00c80c1c304ccd33f3cfc00c3c30f0f0001
noncomputable def c3013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccf2f3cbc3eccc8f3230cbc320ccbf32
noncomputable def c3013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3013tl c3013tr
noncomputable def c3013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3013t⟩
theorem c3013tl_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013tl.values = true := by
  decide +kernel
theorem c3013tr_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013tr.values = true := by
  decide +kernel
theorem c3013t_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3013tl c3013tr (by decide +kernel) c3013tl_closed c3013tr_closed
noncomputable def c3013 : VerifiedNonhalting4 := ⟨c3013M,
  GhostNGram.check_neverHalts c3013M c3013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3013t_closed)⟩
noncomputable def c3014M : Machine 4 := unpackMachine4 1333355437
noncomputable def c3014tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f3c03f0cfc00f000c3c30fcc30f0
noncomputable def c3014tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3f0ffcfff00fcf0f0f3cfcf0cfc
noncomputable def c3014tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c3014tll c3014tlr
noncomputable def c3014trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2ff3433233cbccd3f07fc13334fcd
noncomputable def c3014trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fcfe0cf8f3efcfbffe
noncomputable def c3014tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3014trl c3014trr
noncomputable def c3014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3014tl c3014tr
noncomputable def c3014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3014t⟩
theorem c3014tll_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014tll.values = true := by
  decide +kernel
theorem c3014tlr_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014tlr.values = true := by
  decide +kernel
theorem c3014tl_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c3014tll c3014tlr (by decide +kernel) c3014tll_closed c3014tlr_closed
theorem c3014trl_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014trl.values = true := by
  decide +kernel
theorem c3014trr_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014trr.values = true := by
  decide +kernel
theorem c3014tr_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3014trl c3014trr (by decide +kernel) c3014trl_closed c3014trr_closed
theorem c3014t_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3014tl c3014tr (by decide +kernel) c3014tl_closed c3014tr_closed
noncomputable def c3014 : VerifiedNonhalting4 := ⟨c3014M,
  GhostNGram.check_neverHalts c3014M c3014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3014t_closed)⟩
noncomputable def c3015M : Machine 4 := unpackMachine4 2613355437
noncomputable def c3015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03070c13334cfc00c3c30f0f3cfc
noncomputable def c3015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fcf23ccbf3233cbc3e
noncomputable def c3015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3015tl c3015tr
noncomputable def c3015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3015t⟩
theorem c3015tl_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015tl.values = true := by
  decide +kernel
theorem c3015tr_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015tr.values = true := by
  decide +kernel
theorem c3015t_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3015tl c3015tr (by decide +kernel) c3015tl_closed c3015tr_closed
noncomputable def c3015 : VerifiedNonhalting4 := ⟨c3015M,
  GhostNGram.check_neverHalts c3015M c3015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3015t_closed)⟩
noncomputable def c3016M : Machine 4 := unpackMachine4 3893355437
noncomputable def c3016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0ccb0c1f3f00c133340fcc3f0c3c00c3c30f0f0cfc
noncomputable def c3016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff0f830fcc3ccf2f3c80f23ccbf32c3c8c3e
noncomputable def c3016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3016tl c3016tr
noncomputable def c3016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3016t⟩
theorem c3016tl_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016tl.values = true := by
  decide +kernel
theorem c3016tr_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016tr.values = true := by
  decide +kernel
theorem c3016t_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3016tl c3016tr (by decide +kernel) c3016tl_closed c3016tr_closed
noncomputable def c3016 : VerifiedNonhalting4 := ⟨c3016M,
  GhostNGram.check_neverHalts c3016M c3016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3016t_closed)⟩
noncomputable def c3017M : Machine 4 := unpackMachine4 10293355437
noncomputable def c3017tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c3017tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0f04ccdf337ffc33f3cfc3ff00c1
noncomputable def c3017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c3017tll c3017tlr
noncomputable def c3017trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3c833200c8c32f0c8f32
noncomputable def c3017trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffff830f3c3ff3e00f8c3ef0fbcfe
noncomputable def c3017tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3017trl c3017trr
noncomputable def c3017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3017tl c3017tr
noncomputable def c3017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3017t⟩
theorem c3017tll_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tll.values = true := by
  decide +kernel
theorem c3017tlr_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tlr.values = true := by
  decide +kernel
theorem c3017tl_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c3017tll c3017tlr (by decide +kernel) c3017tll_closed c3017tlr_closed
theorem c3017trl_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017trl.values = true := by
  decide +kernel
theorem c3017trr_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017trr.values = true := by
  decide +kernel
theorem c3017tr_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3017trl c3017trr (by decide +kernel) c3017trl_closed c3017trr_closed
theorem c3017t_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3017tl c3017tr (by decide +kernel) c3017tl_closed c3017tr_closed
noncomputable def c3017 : VerifiedNonhalting4 := ⟨c3017M,
  GhostNGram.check_neverHalts c3017M c3017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3017t_closed)⟩
noncomputable def c3018M : Machine 4 := unpackMachine4 15413355437
noncomputable def c3018tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c3018tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3040c13304ffc03f0cfcf3f3ffc
noncomputable def c3018tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c3018tll c3018tlr
noncomputable def c3018trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2ff3433233cbccd3f07fc13334fcd
noncomputable def c3018trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcfe0cf8f3efcfbffe
noncomputable def c3018tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3018trl c3018trr
noncomputable def c3018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3018tl c3018tr
noncomputable def c3018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3018t⟩
theorem c3018tll_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018tll.values = true := by
  decide +kernel
theorem c3018tlr_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018tlr.values = true := by
  decide +kernel
theorem c3018tl_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c3018tll c3018tlr (by decide +kernel) c3018tll_closed c3018tlr_closed
theorem c3018trl_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018trl.values = true := by
  decide +kernel
theorem c3018trr_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018trr.values = true := by
  decide +kernel
theorem c3018tr_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3018trl c3018trr (by decide +kernel) c3018trl_closed c3018trr_closed
theorem c3018t_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3018tl c3018tr (by decide +kernel) c3018tl_closed c3018tr_closed
noncomputable def c3018 : VerifiedNonhalting4 := ⟨c3018M,
  GhostNGram.check_neverHalts c3018M c3018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3018t_closed)⟩
noncomputable def c3019M : Machine 4 := unpackMachine4 16693355437
noncomputable def c3019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3c833233cbc3e3337cfc0307c3c00c3c3033f3ccd
noncomputable def c3019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3019t⟩
theorem c3019t_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019t.values = true := by
  decide +kernel
noncomputable def c3019 : VerifiedNonhalting4 := ⟨c3019M,
  GhostNGram.check_neverHalts c3019M c3019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3019t_closed)⟩
noncomputable def c3020M : Machine 4 := unpackMachine4 20533355437
noncomputable def c3020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcf3f0ffc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c3020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3fbc3efcfbffe33cbfcd0ccbccd0f04ccd3f34ff2
noncomputable def c3020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3020tl c3020tr
noncomputable def c3020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3020t⟩
theorem c3020tl_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020tl.values = true := by
  decide +kernel
theorem c3020tr_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020tr.values = true := by
  decide +kernel
theorem c3020t_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3020tl c3020tr (by decide +kernel) c3020tl_closed c3020tr_closed
noncomputable def c3020 : VerifiedNonhalting4 := ⟨c3020M,
  GhostNGram.check_neverHalts c3020M c3020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3020t_closed)⟩
noncomputable def c3021M : Machine 4 := unpackMachine4 23093355437
noncomputable def c3021tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f3cf000c3c30fcc03f0
noncomputable def c3021tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07ffc03043fc03f0cfcf3f0ffc
noncomputable def c3021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c3021tll c3021tlr
noncomputable def c3021trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e33c8ff230f8332f334fcdff340f2
noncomputable def c3021trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcfefcf80fe33fbffe
noncomputable def c3021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3021trl c3021trr
noncomputable def c3021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3021tl c3021tr
noncomputable def c3021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3021t⟩
theorem c3021tll_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021tll.values = true := by
  decide +kernel
theorem c3021tlr_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021tlr.values = true := by
  decide +kernel
theorem c3021tl_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c3021tll c3021tlr (by decide +kernel) c3021tll_closed c3021tlr_closed
theorem c3021trl_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021trl.values = true := by
  decide +kernel
theorem c3021trr_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021trr.values = true := by
  decide +kernel
theorem c3021tr_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3021trl c3021trr (by decide +kernel) c3021trl_closed c3021trr_closed
theorem c3021t_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3021tl c3021tr (by decide +kernel) c3021tl_closed c3021tr_closed
noncomputable def c3021 : VerifiedNonhalting4 := ⟨c3021M,
  GhostNGram.check_neverHalts c3021M c3021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3021t_closed)⟩
noncomputable def c3022M : Machine 4 := unpackMachine4 2613395437
noncomputable def c3022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cbc3ef0cbcfd30c83320307cfcc007c3c00c3c3033f0cfd
noncomputable def c3022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3022t⟩
theorem c3022t_closed : every (GhostNGram.checkLocal c3022M c3022S 1) c3022t.values = true := by
  decide +kernel
noncomputable def c3022 : VerifiedNonhalting4 := ⟨c3022M,
  GhostNGram.check_neverHalts c3022M c3022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3022t_closed)⟩
noncomputable def c3023M : Machine 4 := unpackMachine4 15413395437
noncomputable def c3023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc3ef0f833233f7cfd33cbc0133f3cfcf0f0030f0c0c3c03f00c1
noncomputable def c3023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3023t⟩
theorem c3023t_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023t.values = true := by
  decide +kernel
noncomputable def c3023 : VerifiedNonhalting4 := ⟨c3023M,
  GhostNGram.check_neverHalts c3023M c3023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3023t_closed)⟩
noncomputable def c3024M : Machine 4 := unpackMachine4 1333435437
noncomputable def c3024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c133f4cfcf3f00c1f0f00fc00c3c3030f30fc
noncomputable def c3024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc3e0f3f3cffcc8cf20ccb3323ccbcf2
noncomputable def c3024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3024tl c3024tr
noncomputable def c3024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3024t⟩
theorem c3024tl_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024tl.values = true := by
  decide +kernel
theorem c3024tr_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024tr.values = true := by
  decide +kernel
theorem c3024t_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3024tl c3024tr (by decide +kernel) c3024tl_closed c3024tr_closed
noncomputable def c3024 : VerifiedNonhalting4 := ⟨c3024M,
  GhostNGram.check_neverHalts c3024M c3024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3024t_closed)⟩
noncomputable def c3025M : Machine 4 := unpackMachine4 10293435437
noncomputable def c3025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x304ffcfff0cfcfcf00fcf3f3c3cffc0c3c03c0030f0c3f30f3c0f3c
noncomputable def c3025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3fcfe3cfbf3efffbc3e33c8ff2fff4cfdf3f4ffd0cc833e
noncomputable def c3025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3025tl c3025tr
noncomputable def c3025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3025t⟩
theorem c3025tl_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025tl.values = true := by
  decide +kernel
theorem c3025tr_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025tr.values = true := by
  decide +kernel
theorem c3025t_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3025tl c3025tr (by decide +kernel) c3025tl_closed c3025tr_closed
noncomputable def c3025 : VerifiedNonhalting4 := ⟨c3025M,
  GhostNGram.check_neverHalts c3025M c3025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3025t_closed)⟩
noncomputable def c3026M : Machine 4 := unpackMachine4 14133435437
noncomputable def c3026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0f833233c83ff33f7cfc0307c3c00c3c3033f3cfd
noncomputable def c3026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3026t⟩
theorem c3026t_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026t.values = true := by
  decide +kernel
noncomputable def c3026 : VerifiedNonhalting4 := ⟨c3026M,
  GhostNGram.check_neverHalts c3026M c3026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3026t_closed)⟩
noncomputable def c3027M : Machine 4 := unpackMachine4 15413435437
noncomputable def c3027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0f833233c83ff33f7cfc0307c3c00c3c3033f3cfd
noncomputable def c3027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3027t⟩
theorem c3027t_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027t.values = true := by
  decide +kernel
noncomputable def c3027 : VerifiedNonhalting4 := ⟨c3027M,
  GhostNGram.check_neverHalts c3027M c3027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3027t_closed)⟩
noncomputable def c3028M : Machine 4 := unpackMachine4 16693435437
noncomputable def c3028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c3028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3f83ff3fffc3ef3f433233c8cfe
noncomputable def c3028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3028tl c3028tr
noncomputable def c3028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3028t⟩
theorem c3028tl_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028tl.values = true := by
  decide +kernel
theorem c3028tr_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028tr.values = true := by
  decide +kernel
theorem c3028t_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3028tl c3028tr (by decide +kernel) c3028tl_closed c3028tr_closed
noncomputable def c3028 : VerifiedNonhalting4 := ⟨c3028M,
  GhostNGram.check_neverHalts c3028M c3028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3028t_closed)⟩
noncomputable def c3029M : Machine 4 := unpackMachine4 20533435437
noncomputable def c3029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff3fcbc3ef3f433233cbcfe
noncomputable def c3029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3029tl c3029tr
noncomputable def c3029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3029t⟩
theorem c3029tl_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029tl.values = true := by
  decide +kernel
theorem c3029tr_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029tr.values = true := by
  decide +kernel
theorem c3029t_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3029tl c3029tr (by decide +kernel) c3029tl_closed c3029tr_closed
noncomputable def c3029 : VerifiedNonhalting4 := ⟨c3029M,
  GhostNGram.check_neverHalts c3029M c3029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3029t_closed)⟩
noncomputable def c3030M : Machine 4 := unpackMachine4 23093435437
noncomputable def c3030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40c13ff3ffc0f04cfcf3f03f000c3c30f0f03fc
noncomputable def c3030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3ffbffe0ffccfef3f8ff233c83f2f0f83fe
noncomputable def c3030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3030tl c3030tr
noncomputable def c3030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3030t⟩
theorem c3030tl_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030tl.values = true := by
  decide +kernel
theorem c3030tr_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030tr.values = true := by
  decide +kernel
theorem c3030t_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3030tl c3030tr (by decide +kernel) c3030tl_closed c3030tr_closed
noncomputable def c3030 : VerifiedNonhalting4 := ⟨c3030M,
  GhostNGram.check_neverHalts c3030M c3030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3030t_closed)⟩
noncomputable def c3031M : Machine 4 := unpackMachine4 117315457
noncomputable def c3031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fb00333c8f32fccbcf20ccb0c1f037cfc00c0cfc0307332
noncomputable def c3031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3031t⟩
theorem c3031t_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031t.values = true := by
  decide +kernel
noncomputable def c3031 : VerifiedNonhalting4 := ⟨c3031M,
  GhostNGram.check_neverHalts c3031M c3031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3031t_closed)⟩
noncomputable def c3032M : Machine 4 := unpackMachine4 181315457
noncomputable def c3032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c307c0d00c800100c0cfcf3f00c1
noncomputable def c3032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300333cbcf2f0f8f32f0c8332cccbf32
noncomputable def c3032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3032tl c3032tr
noncomputable def c3032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3032t⟩
theorem c3032tl_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tl.values = true := by
  decide +kernel
theorem c3032tr_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tr.values = true := by
  decide +kernel
theorem c3032t_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3032tl c3032tr (by decide +kernel) c3032tl_closed c3032tr_closed
noncomputable def c3032 : VerifiedNonhalting4 := ⟨c3032M,
  GhostNGram.check_neverHalts c3032M c3032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3032t_closed)⟩
noncomputable def c3033M : Machine 4 := unpackMachine4 245315457
noncomputable def c3033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbc0d00c80c100c0cfcf3f30c1
noncomputable def c3033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcf2f0fbf320ccb3323cc8cf2
noncomputable def c3033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3033tl c3033tr
noncomputable def c3033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3033t⟩
theorem c3033tl_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033tl.values = true := by
  decide +kernel
theorem c3033tr_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033tr.values = true := by
  decide +kernel
theorem c3033t_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3033tl c3033tr (by decide +kernel) c3033tl_closed c3033tr_closed
noncomputable def c3033 : VerifiedNonhalting4 := ⟨c3033M,
  GhostNGram.check_neverHalts c3033M c3033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3033t_closed)⟩
noncomputable def c3034M : Machine 4 := unpackMachine4 309315457
noncomputable def c3034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003f0f800333c8f32fccbcf20ccb0c1f037cfc00c0cfc0307332
noncomputable def c3034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3034t⟩
theorem c3034t_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034t.values = true := by
  decide +kernel
noncomputable def c3034 : VerifiedNonhalting4 := ⟨c3034M,
  GhostNGram.check_neverHalts c3034M c3034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3034t_closed)⟩
noncomputable def c3035M : Machine 4 := unpackMachine4 565315457
noncomputable def c3035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ec00fc320cc8cf20307c0d00c0cfcf3f0c32
noncomputable def c3035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3035t⟩
theorem c3035t_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035t.values = true := by
  decide +kernel
noncomputable def c3035 : VerifiedNonhalting4 := ⟨c3035M,
  GhostNGram.check_neverHalts c3035M c3035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3035t_closed)⟩
noncomputable def c3036M : Machine 4 := unpackMachine4 885315457
noncomputable def c3036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcf2f0fbf32ccc8f3233cbc32f034c32030403033f3cfcc304332
noncomputable def c3036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3036t⟩
theorem c3036t_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036t.values = true := by
  decide +kernel
noncomputable def c3036 : VerifiedNonhalting4 := ⟨c3036M,
  GhostNGram.check_neverHalts c3036M c3036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3036t_closed)⟩
noncomputable def c3037M : Machine 4 := unpackMachine4 949315457
noncomputable def c3037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330cfcf2fcc8cf2f0fb332f034332030403033f3cfcc304f32
noncomputable def c3037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3037t⟩
theorem c3037t_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037t.values = true := by
  decide +kernel
noncomputable def c3037 : VerifiedNonhalting4 := ⟨c3037M,
  GhostNGram.check_neverHalts c3037M c3037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3037t_closed)⟩
noncomputable def c3038M : Machine 4 := unpackMachine4 1205315457
noncomputable def c3038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cccf2f3cbc3e0307c0d00c0cfcf3f0332
noncomputable def c3038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3038t⟩
theorem c3038t_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038t.values = true := by
  decide +kernel
noncomputable def c3038 : VerifiedNonhalting4 := ⟨c3038M,
  GhostNGram.check_neverHalts c3038M c3038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3038t_closed)⟩
noncomputable def c3039M : Machine 4 := unpackMachine4 1333355457
noncomputable def c3039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc1f034cc13ff00c10f070f0cfc333000c303003c0cfc
noncomputable def c3039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0ffcfbcfefff8ff2f0f8332f337fcd33c833e
noncomputable def c3039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3039tl c3039tr
noncomputable def c3039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3039t⟩
theorem c3039tl_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tl.values = true := by
  decide +kernel
theorem c3039tr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tr.values = true := by
  decide +kernel
theorem c3039t_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3039tl c3039tr (by decide +kernel) c3039tl_closed c3039tr_closed
noncomputable def c3039 : VerifiedNonhalting4 := ⟨c3039M,
  GhostNGram.check_neverHalts c3039M c3039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3039t_closed)⟩
noncomputable def c3040M : Machine 4 := unpackMachine4 7733355457
noncomputable def c3040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0dfc34f0103043c133f0ffc00c00f000f0c01
noncomputable def c3040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3ff3ef3fbffe3fc803eff3433233cbc3e
noncomputable def c3040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3040tl c3040tr
noncomputable def c3040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3040t⟩
theorem c3040tl_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tl.values = true := by
  decide +kernel
theorem c3040tr_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tr.values = true := by
  decide +kernel
theorem c3040t_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3040tl c3040tr (by decide +kernel) c3040tl_closed c3040tr_closed
noncomputable def c3040 : VerifiedNonhalting4 := ⟨c3040M,
  GhostNGram.check_neverHalts c3040M c3040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3040t_closed)⟩
noncomputable def c3041M : Machine 4 := unpackMachine4 10293355457
noncomputable def c3041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37c0dfc37ccd3ff00c100c00f033f03c1
noncomputable def c3041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ff3fbffe303fc3e33c8ff200fbf3e
noncomputable def c3041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3041tl c3041tr
noncomputable def c3041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3041t⟩
theorem c3041tl_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tl.values = true := by
  decide +kernel
theorem c3041tr_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tr.values = true := by
  decide +kernel
theorem c3041t_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3041tl c3041tr (by decide +kernel) c3041tl_closed c3041tr_closed
noncomputable def c3041 : VerifiedNonhalting4 := ⟨c3041M,
  GhostNGram.check_neverHalts c3041M c3041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3041t_closed)⟩
noncomputable def c3042M : Machine 4 := unpackMachine4 15413355457
noncomputable def c3042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c34c0df0343c10307cc1ff04f013007c0133f003003c00fc3ff3f01
noncomputable def c3042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f00fcc3ff3f8f3efcfbffe30f8ff200f8332f337fcd33cbc3e
noncomputable def c3042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3042tl c3042tr
noncomputable def c3042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3042t⟩
theorem c3042tl_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042tl.values = true := by
  decide +kernel
theorem c3042tr_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042tr.values = true := by
  decide +kernel
theorem c3042t_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3042tl c3042tr (by decide +kernel) c3042tl_closed c3042tr_closed
noncomputable def c3042 : VerifiedNonhalting4 := ⟨c3042M,
  GhostNGram.check_neverHalts c3042M c3042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3042t_closed)⟩
noncomputable def c3043M : Machine 4 := unpackMachine4 20533355457
noncomputable def c3043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc343c13037c0d33f0ffc00c00f003f00c1
noncomputable def c3043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffcfefff803f3fcbc3eff3433233cbf3e
noncomputable def c3043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3043tl c3043tr
noncomputable def c3043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3043t⟩
theorem c3043tl_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tl.values = true := by
  decide +kernel
theorem c3043tr_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tr.values = true := by
  decide +kernel
theorem c3043t_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3043tl c3043tr (by decide +kernel) c3043tl_closed c3043tr_closed
noncomputable def c3043 : VerifiedNonhalting4 := ⟨c3043M,
  GhostNGram.check_neverHalts c3043M c3043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3043t_closed)⟩
noncomputable def c3044M : Machine 4 := unpackMachine4 23093355457
noncomputable def c3044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37c0dfc37ccd3ff00c100c03f033f03c1
noncomputable def c3044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff3fbffe30fff3e33c8ff2f0f80fe
noncomputable def c3044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3044tl c3044tr
noncomputable def c3044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3044t⟩
theorem c3044tl_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044tl.values = true := by
  decide +kernel
theorem c3044tr_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044tr.values = true := by
  decide +kernel
theorem c3044t_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3044tl c3044tr (by decide +kernel) c3044tl_closed c3044tr_closed
noncomputable def c3044 : VerifiedNonhalting4 := ⟨c3044M,
  GhostNGram.check_neverHalts c3044M c3044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3044t_closed)⟩
noncomputable def c3045M : Machine 4 := unpackMachine4 181395457
noncomputable def c3045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f0c833233c80c1f0f7cfc00c0cfcc004c32
noncomputable def c3045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3045t⟩
theorem c3045t_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045t.values = true := by
  decide +kernel
noncomputable def c3045 : VerifiedNonhalting4 := ⟨c3045M,
  GhostNGram.check_neverHalts c3045M c3045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3045t_closed)⟩
noncomputable def c3046M : Machine 4 := unpackMachine4 245395457
noncomputable def c3046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbc3dc0c80c100c0cfcf3f30c1
noncomputable def c3046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fcf2f0fbf320ccb3323cc8cf2
noncomputable def c3046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3046tl c3046tr
noncomputable def c3046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3046t⟩
theorem c3046tl_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046tl.values = true := by
  decide +kernel
theorem c3046tr_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046tr.values = true := by
  decide +kernel
theorem c3046t_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3046tl c3046tr (by decide +kernel) c3046tl_closed c3046tr_closed
noncomputable def c3046 : VerifiedNonhalting4 := ⟨c3046M,
  GhostNGram.check_neverHalts c3046M c3046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3046t_closed)⟩
noncomputable def c3047M : Machine 4 := unpackMachine4 309395457
noncomputable def c3047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00c003c00fcf2fcc8cf2f0fb332f0f4332030403033f3cfcc304f32
noncomputable def c3047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3047t⟩
theorem c3047t_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047t.values = true := by
  decide +kernel
noncomputable def c3047 : VerifiedNonhalting4 := ⟨c3047M,
  GhostNGram.check_neverHalts c3047M c3047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3047t_closed)⟩
noncomputable def c3048M : Machine 4 := unpackMachine4 437395457
noncomputable def c3048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0330fbc3e0cc8c3df0f4cf2f004cfcf3f3c3c00c0c3c03f00c1
noncomputable def c3048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3048t⟩
theorem c3048t_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048t.values = true := by
  decide +kernel
noncomputable def c3048 : VerifiedNonhalting4 := ⟨c3048M,
  GhostNGram.check_neverHalts c3048M c3048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3048t_closed)⟩
noncomputable def c3049M : Machine 4 := unpackMachine4 501395457
noncomputable def c3049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c33233cbc3e0304c3d00c0cfcf3f3c3d
noncomputable def c3049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3049t⟩
theorem c3049t_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049t.values = true := by
  decide +kernel
noncomputable def c3049 : VerifiedNonhalting4 := ⟨c3049M,
  GhostNGram.check_neverHalts c3049M c3049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3049t_closed)⟩
noncomputable def c3050M : Machine 4 := unpackMachine4 565395457
noncomputable def c3050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc030cc8cf230f80c130f4cfc00c00fcf3f3c3d
noncomputable def c3050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3050t⟩
theorem c3050t_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050t.values = true := by
  decide +kernel
noncomputable def c3050 : VerifiedNonhalting4 := ⟨c3050M,
  GhostNGram.check_neverHalts c3050M c3050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3050t_closed)⟩
noncomputable def c3051M : Machine 4 := unpackMachine4 821395457
noncomputable def c3051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cccf2f0f433230fbc010304cfc00c00fcf3f0c3d
noncomputable def c3051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3051t⟩
theorem c3051t_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051t.values = true := by
  decide +kernel
noncomputable def c3051 : VerifiedNonhalting4 := ⟨c3051M,
  GhostNGram.check_neverHalts c3051M c3051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3051t_closed)⟩
noncomputable def c3052M : Machine 4 := unpackMachine4 885395457
noncomputable def c3052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233cbc3e0307c3d00c0cfcf3f3c32
noncomputable def c3052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3052t⟩
theorem c3052t_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052t.values = true := by
  decide +kernel
noncomputable def c3052 : VerifiedNonhalting4 := ⟨c3052M,
  GhostNGram.check_neverHalts c3052M c3052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3052t_closed)⟩
noncomputable def c3053M : Machine 4 := unpackMachine4 949395457
noncomputable def c3053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330cc8cf2f0f80c100c0cfcf3f3c3d
noncomputable def c3053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3053t⟩
theorem c3053t_closed : every (GhostNGram.checkLocal c3053M c3053S 1) c3053t.values = true := by
  decide +kernel
noncomputable def c3053 : VerifiedNonhalting4 := ⟨c3053M,
  GhostNGram.check_neverHalts c3053M c3053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3053t_closed)⟩
noncomputable def c3054M : Machine 4 := unpackMachine4 1077395457
noncomputable def c3054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330cc8cf2f0f80c100c0cfcf3f3c3d
noncomputable def c3054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3054t⟩
theorem c3054t_closed : every (GhostNGram.checkLocal c3054M c3054S 1) c3054t.values = true := by
  decide +kernel
noncomputable def c3054 : VerifiedNonhalting4 := ⟨c3054M,
  GhostNGram.check_neverHalts c3054M c3054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3054t_closed)⟩
noncomputable def c3055M : Machine 4 := unpackMachine4 7733435457
noncomputable def c3055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3dfcf4cc10f04fc133f0ffc00c00f00cf00c1
noncomputable def c3055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff3ef3fbffe3fcbc3efff433233c833e
noncomputable def c3055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3055tl c3055tr
noncomputable def c3055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3055t⟩
theorem c3055tl_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055tl.values = true := by
  decide +kernel
theorem c3055tr_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055tr.values = true := by
  decide +kernel
theorem c3055t_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3055tl c3055tr (by decide +kernel) c3055tl_closed c3055tr_closed
noncomputable def c3055 : VerifiedNonhalting4 := ⟨c3055M,
  GhostNGram.check_neverHalts c3055M c3055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3055t_closed)⟩
noncomputable def c3056M : Machine 4 := unpackMachine4 10293435457
noncomputable def c3056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7c3dfcf7cfd3ff00c100c00f033f03c1
noncomputable def c3056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3fbffe333c33e33c8ff2f0fbf3e
noncomputable def c3056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3056tl c3056tr
noncomputable def c3056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3056t⟩
theorem c3056tl_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056tl.values = true := by
  decide +kernel
theorem c3056tr_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056tr.values = true := by
  decide +kernel
theorem c3056t_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3056tl c3056tr (by decide +kernel) c3056tl_closed c3056tr_closed
noncomputable def c3056 : VerifiedNonhalting4 := ⟨c3056M,
  GhostNGram.check_neverHalts c3056M c3056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3056t_closed)⟩
noncomputable def c3057M : Machine 4 := unpackMachine4 14133435457
noncomputable def c3057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307cfcf0040fc00c0c3cf0f0cfc
noncomputable def c3057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ef0f433233cbc3e
noncomputable def c3057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3057tl c3057tr
noncomputable def c3057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3057t⟩
theorem c3057tl_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057tl.values = true := by
  decide +kernel
theorem c3057tr_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057tr.values = true := by
  decide +kernel
theorem c3057t_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3057tl c3057tr (by decide +kernel) c3057tl_closed c3057tr_closed
noncomputable def c3057 : VerifiedNonhalting4 := ⟨c3057M,
  GhostNGram.check_neverHalts c3057M c3057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3057t_closed)⟩
noncomputable def c3058M : Machine 4 := unpackMachine4 20533435457
noncomputable def c3058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f43c1f0f4cfd0ff0ffc00c03f033f00c1
noncomputable def c3058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffe33fc3ff3fcbc3efff433233cbcfe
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
noncomputable def c3059M : Machine 4 := unpackMachine4 23093435457
noncomputable def c3059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0f07c3df3f4ffc00c03f033f00c1
noncomputable def c3059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffcfe33c8ff2f0f83fe
noncomputable def c3059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3059tl c3059tr
noncomputable def c3059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3059t⟩
theorem c3059tl_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tl.values = true := by
  decide +kernel
theorem c3059tr_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tr.values = true := by
  decide +kernel
theorem c3059t_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3059tl c3059tr (by decide +kernel) c3059tl_closed c3059tr_closed
noncomputable def c3059 : VerifiedNonhalting4 := ⟨c3059M,
  GhostNGram.check_neverHalts c3059M c3059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3059t_closed)⟩
noncomputable def c3060M : Machine 4 := unpackMachine4 1589283497
noncomputable def c3060tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4464382003201cfdc400000643820001e88c80419e00039f80000000c80407c8003f71000e00373500000fd1c9c3e7839fb7100004fd118000000000600f9e0000180dd9c0001630003fa2dcd4
noncomputable def c3060tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe6ec000dd3f3cd8073b7b01f33f478dece5800040301f200038dc00c807ee475a10000100c0000e7e8e64210000100c003fa23a9201eb3f45a380038003a92000e01fa399cb40000403
noncomputable def c3060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883345038) c3060tl c3060tr
noncomputable def c3060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x39f803f00739fa3e88c0018000), (unpackWindows 12 3 5 0x3e799e6c07c8019e6edbb3ace5b9685a1084200038000), c3060t⟩
theorem c3060tl_closed : every (GhostNGram.checkLocal c3060M c3060S 2) c3060tl.values = true := by
  decide +kernel
theorem c3060tr_closed : every (GhostNGram.checkLocal c3060M c3060S 2) c3060tr.values = true := by
  decide +kernel
theorem c3060t_closed : every (GhostNGram.checkLocal c3060M c3060S 2) c3060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883345038) c3060tl c3060tr (by decide +kernel) c3060tl_closed c3060tr_closed
noncomputable def c3060 : VerifiedNonhalting4 := ⟨c3060M,
  GhostNGram.check_neverHalts c3060M c3060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3060t_closed)⟩
noncomputable def c3061M : Machine 4 := unpackMachine4 1717283497
noncomputable def c3061tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1ea000f98400a806fe610000000c804f5c0df25dc0570000dfc000071a3201000e0026b10f5c0dfa5ac3d7037f2ed00003f8d18000000000600f5c000018000003e36a70003f1a9ac4
noncomputable def c3061tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b85806fd6bae2e01be5cc00a807cc3701ea000309c07abf8dc27ae1601bf52c003f1a3892000e01f1b58078bf8d48e0000d190e08078800048e000e000e2480000dfc6d6
noncomputable def c3061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c3061tl c3061tr
noncomputable def c3061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x37f003e006f7f1bc68c0018000), (unpackWindows 5 3 5 0x1eb801ea00540038000), c3061t⟩
theorem c3061tl_closed : every (GhostNGram.checkLocal c3061M c3061S 2) c3061tl.values = true := by
  decide +kernel
theorem c3061tr_closed : every (GhostNGram.checkLocal c3061M c3061S 2) c3061tr.values = true := by
  decide +kernel
theorem c3061t_closed : every (GhostNGram.checkLocal c3061M c3061S 2) c3061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c3061tl c3061tr (by decide +kernel) c3061tl_closed c3061tr_closed
noncomputable def c3061 : VerifiedNonhalting4 := ⟨c3061M,
  GhostNGram.check_neverHalts c3061M c3061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3061t_closed)⟩
noncomputable def c3062M : Machine 4 := unpackMachine4 2165283497
noncomputable def c3062tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x49ce0000e0800b8071f6939ce0000e0800079e320105f4000e3e0000000320101ee000fda4003f9edbcc3df438fb2f0003800dbcccf74000163000000001803df4000060000047cf18000003f3ee72fac806ded4
noncomputable def c3062tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbeb201c6bec07bc7cfd37002e01fb4fc07b8000d37000038f9f7bba58000483d67a000f4df59a80036c6000e000e648003f9e399201e60001a3b4b4800038200000190e080003c6438201e71f3da38003807e7de
noncomputable def c3062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551422718850) c3062tl c3062tr
noncomputable def c3062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x38f803f00718f9fe78c0018000), (unpackWindows 13 3 5 0x6b3dcf747beafac80f7002fdd2f4b4ad2749ce739c0038000), c3062t⟩
theorem c3062tl_closed : every (GhostNGram.checkLocal c3062M c3062S 2) c3062tl.values = true := by
  decide +kernel
theorem c3062tr_closed : every (GhostNGram.checkLocal c3062M c3062S 2) c3062tr.values = true := by
  decide +kernel
theorem c3062t_closed : every (GhostNGram.checkLocal c3062M c3062S 2) c3062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551422718850) c3062tl c3062tr (by decide +kernel) c3062tl_closed c3062tr_closed
noncomputable def c3062 : VerifiedNonhalting4 := ⟨c3062M,
  GhostNGram.check_neverHalts c3062M c3062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3062t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
