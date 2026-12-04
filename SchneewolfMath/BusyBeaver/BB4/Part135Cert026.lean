import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c3082M : Machine 4 := unpackMachine4 8897907497
noncomputable def c3082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3320fc80c133f0ffc0ff4c3c0cf0cf000c03303fc0f3c
noncomputable def c3082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fff3f03fcf3fccccf33fcff0f
noncomputable def c3082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3082tl c3082tr
noncomputable def c3082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3082t⟩
theorem c3082tl_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082tl.values = true := by
  decide +kernel
theorem c3082tr_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082tr.values = true := by
  decide +kernel
theorem c3082t_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3082tl c3082tr (by decide +kernel) c3082tl_closed c3082tr_closed
noncomputable def c3082 : VerifiedNonhalting4 := ⟨c3082M,
  GhostNGram.check_neverHalts c3082M c3082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3082t_closed)⟩
noncomputable def c3083M : Machine 4 := unpackMachine4 8974707497
noncomputable def c3083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf4ffc00040c133c0ff000c0c303cc0cfc
noncomputable def c3083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f0c3ff0f0fc80ce0ff40320cc800f
noncomputable def c3083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3083tl c3083tr
noncomputable def c3083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3083t⟩
theorem c3083tl_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tl.values = true := by
  decide +kernel
theorem c3083tr_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tr.values = true := by
  decide +kernel
theorem c3083t_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3083tl c3083tr (by decide +kernel) c3083tl_closed c3083tr_closed
noncomputable def c3083 : VerifiedNonhalting4 := ⟨c3083M,
  GhostNGram.check_neverHalts c3083M c3083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3083t_closed)⟩
noncomputable def c3084M : Machine 4 := unpackMachine4 8981107497
noncomputable def c3084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4ffc0304ff000c033033c0cfc
noncomputable def c3084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c0ce0ff43320fcbc0f
noncomputable def c3084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3084tl c3084tr
noncomputable def c3084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3084t⟩
theorem c3084tl_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tl.values = true := by
  decide +kernel
theorem c3084tr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tr.values = true := by
  decide +kernel
theorem c3084t_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3084tl c3084tr (by decide +kernel) c3084tl_closed c3084tr_closed
noncomputable def c3084 : VerifiedNonhalting4 := ⟨c3084M,
  GhostNGram.check_neverHalts c3084M c3084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3084t_closed)⟩
noncomputable def c3085M : Machine 4 := unpackMachine4 8984307497
noncomputable def c3085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4ffc0c040c133c0ff000c0c303cc0cfc
noncomputable def c3085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf0cc83f203f43fd00c80ce
noncomputable def c3085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3085tl c3085tr
noncomputable def c3085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3085t⟩
theorem c3085tl_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tl.values = true := by
  decide +kernel
theorem c3085tr_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tr.values = true := by
  decide +kernel
theorem c3085t_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3085tl c3085tr (by decide +kernel) c3085tl_closed c3085tr_closed
noncomputable def c3085 : VerifiedNonhalting4 := ⟨c3085M,
  GhostNGram.check_neverHalts c3085M c3085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3085t_closed)⟩
noncomputable def c3086M : Machine 4 := unpackMachine4 8987507497
noncomputable def c3086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c0ce0cc83f2f03cf3d0304c3d33f003033c0ff03ff03fd
noncomputable def c3086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3086t⟩
theorem c3086t_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086t.values = true := by
  decide +kernel
noncomputable def c3086 : VerifiedNonhalting4 := ⟨c3086M,
  GhostNGram.check_neverHalts c3086M c3086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3086t_closed)⟩
noncomputable def c3087M : Machine 4 := unpackMachine4 9000307497
noncomputable def c3087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c0fe0cc83f2f03cf3d0304c3d33f003033c0ff03ff03fd
noncomputable def c3087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3087t⟩
theorem c3087t_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087t.values = true := by
  decide +kernel
noncomputable def c3087 : VerifiedNonhalting4 := ⟨c3087M,
  GhostNGram.check_neverHalts c3087M c3087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3087t_closed)⟩
noncomputable def c3088M : Machine 4 := unpackMachine4 9013107497
noncomputable def c3088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff00c10f04ff000c0cf00fc0cfc
noncomputable def c3088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c0fe0ff43320fcbc0f
noncomputable def c3088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3088tl c3088tr
noncomputable def c3088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3088t⟩
theorem c3088tl_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088tl.values = true := by
  decide +kernel
theorem c3088tr_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088tr.values = true := by
  decide +kernel
theorem c3088t_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3088tl c3088tr (by decide +kernel) c3088tl_closed c3088tr_closed
noncomputable def c3088 : VerifiedNonhalting4 := ⟨c3088M,
  GhostNGram.check_neverHalts c3088M c3088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3088t_closed)⟩
noncomputable def c3089M : Machine 4 := unpackMachine4 9016307497
noncomputable def c3089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40c10f04cfc00c0cf03fc0ffc
noncomputable def c3089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c0fe0ff43320fcbc0f
noncomputable def c3089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3089tl c3089tr
noncomputable def c3089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3089t⟩
theorem c3089tl_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tl.values = true := by
  decide +kernel
theorem c3089tr_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tr.values = true := by
  decide +kernel
theorem c3089t_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3089tl c3089tr (by decide +kernel) c3089tl_closed c3089tr_closed
noncomputable def c3089 : VerifiedNonhalting4 := ⟨c3089M,
  GhostNGram.check_neverHalts c3089M c3089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3089t_closed)⟩
noncomputable def c3090M : Machine 4 := unpackMachine4 9019507497
noncomputable def c3090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c0fe0cc83f2f03cf3d0304c3d33f003033c0ff03ff03fd
noncomputable def c3090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3090t⟩
theorem c3090t_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090t.values = true := by
  decide +kernel
noncomputable def c3090 : VerifiedNonhalting4 := ⟨c3090M,
  GhostNGram.check_neverHalts c3090M c3090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3090t_closed)⟩
noncomputable def c3091M : Machine 4 := unpackMachine4 10245107497
noncomputable def c3091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc03073f03fc0cfcc3c0cf000c303003c03f0
noncomputable def c3091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c30e3c3bc0f0cc83f20f04fc10ff4c0e
noncomputable def c3091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c3091tl c3091tr
noncomputable def c3091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3091t⟩
theorem c3091tl_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091tl.values = true := by
  decide +kernel
theorem c3091tr_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091tr.values = true := by
  decide +kernel
theorem c3091t_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c3091tl c3091tr (by decide +kernel) c3091tl_closed c3091tr_closed
noncomputable def c3091 : VerifiedNonhalting4 := ⟨c3091M,
  GhostNGram.check_neverHalts c3091M c3091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3091t_closed)⟩
noncomputable def c3092M : Machine 4 := unpackMachine4 10248307497
noncomputable def c3092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c103f40c13ff3001c304ff0ffc0cf000c3c30f3c0cfc
noncomputable def c3092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf3c383cef03cf320fc8c320ff4ffd0cc8c0e
noncomputable def c3092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3092tl c3092tr
noncomputable def c3092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3092t⟩
theorem c3092tl_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tl.values = true := by
  decide +kernel
theorem c3092tr_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tr.values = true := by
  decide +kernel
theorem c3092t_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3092tl c3092tr (by decide +kernel) c3092tl_closed c3092tr_closed
noncomputable def c3092 : VerifiedNonhalting4 := ⟨c3092M,
  GhostNGram.check_neverHalts c3092M c3092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3092t_closed)⟩
noncomputable def c3093M : Machine 4 := unpackMachine4 10267507497
noncomputable def c3093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03040fd33c0ff000c0c303cc0cfc
noncomputable def c3093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33cc0e0cc83f20038f0e
noncomputable def c3093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3093tl c3093tr
noncomputable def c3093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3093t⟩
theorem c3093tl_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tl.values = true := by
  decide +kernel
theorem c3093tr_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tr.values = true := by
  decide +kernel
theorem c3093t_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3093tl c3093tr (by decide +kernel) c3093tl_closed c3093tr_closed
noncomputable def c3093 : VerifiedNonhalting4 := ⟨c3093M,
  GhostNGram.check_neverHalts c3093M c3093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3093t_closed)⟩
noncomputable def c3094M : Machine 4 := unpackMachine4 10270707497
noncomputable def c3094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03040fd33c0ff000c0c303cc0cfc
noncomputable def c3094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33cf0e0cc83f2303800f
noncomputable def c3094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3094tl c3094tr
noncomputable def c3094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3094t⟩
theorem c3094tl_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094tl.values = true := by
  decide +kernel
theorem c3094tr_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094tr.values = true := by
  decide +kernel
theorem c3094t_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3094tl c3094tr (by decide +kernel) c3094tl_closed c3094tr_closed
noncomputable def c3094 : VerifiedNonhalting4 := ⟨c3094M,
  GhostNGram.check_neverHalts c3094M c3094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3094t_closed)⟩
noncomputable def c3095M : Machine 4 := unpackMachine4 10277107497
noncomputable def c3095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cfc3ff00c1f3c0ff000c3c3033c3ff0
noncomputable def c3095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0ffbc0ff33cc3e3ff43320fc8f3e
noncomputable def c3095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3095tl c3095tr
noncomputable def c3095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3095t⟩
theorem c3095tl_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095tl.values = true := by
  decide +kernel
theorem c3095tr_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095tr.values = true := by
  decide +kernel
theorem c3095t_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3095tl c3095tr (by decide +kernel) c3095tl_closed c3095tr_closed
noncomputable def c3095 : VerifiedNonhalting4 := ⟨c3095M,
  GhostNGram.check_neverHalts c3095M c3095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3095t_closed)⟩
noncomputable def c3096M : Machine 4 := unpackMachine4 10280307497
noncomputable def c3096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307c010304cfc00c0cf03fc0ffc
noncomputable def c3096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33cc3e0ff43320fc8f3e
noncomputable def c3096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c3096tl c3096tr
noncomputable def c3096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3096t⟩
theorem c3096tl_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096tl.values = true := by
  decide +kernel
theorem c3096tr_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096tr.values = true := by
  decide +kernel
theorem c3096t_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c3096tl c3096tr (by decide +kernel) c3096tl_closed c3096tr_closed
noncomputable def c3096 : VerifiedNonhalting4 := ⟨c3096M,
  GhostNGram.check_neverHalts c3096M c3096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3096t_closed)⟩
noncomputable def c3097M : Machine 4 := unpackMachine4 10293107497
noncomputable def c3097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03043c13fc00fc00c00f033c0cfc
noncomputable def c3097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf3cf8c0f0fc803e30fbc0f
noncomputable def c3097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3097tl c3097tr
noncomputable def c3097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3097t⟩
theorem c3097tl_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tl.values = true := by
  decide +kernel
theorem c3097tr_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tr.values = true := by
  decide +kernel
theorem c3097t_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3097tl c3097tr (by decide +kernel) c3097tl_closed c3097tr_closed
noncomputable def c3097 : VerifiedNonhalting4 := ⟨c3097M,
  GhostNGram.check_neverHalts c3097M c3097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3097t_closed)⟩
noncomputable def c3098M : Machine 4 := unpackMachine4 10296307497
noncomputable def c3098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cf3e0fc8c3ef03c3fd03040fd33f003033c0ff03ff0332
noncomputable def c3098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3098t⟩
theorem c3098t_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098t.values = true := by
  decide +kernel
noncomputable def c3098 : VerifiedNonhalting4 := ⟨c3098M,
  GhostNGram.check_neverHalts c3098M c3098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3098t_closed)⟩
noncomputable def c3099M : Machine 4 := unpackMachine4 10299507497
noncomputable def c3099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c0fe30f8f3ef03c33203043fd33f003033c0ff03ff03f2
noncomputable def c3099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3099t⟩
theorem c3099t_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099t.values = true := by
  decide +kernel
noncomputable def c3099 : VerifiedNonhalting4 := ⟨c3099M,
  GhostNGram.check_neverHalts c3099M c3099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3099t_closed)⟩
noncomputable def c3100M : Machine 4 := unpackMachine4 10302707497
noncomputable def c3100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c0cff33fc0f30f8f3efc3c33203043fd33f003033c0ff03ff03f2
noncomputable def c3100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3100t⟩
theorem c3100t_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100t.values = true := by
  decide +kernel
noncomputable def c3100 : VerifiedNonhalting4 := ⟨c3100M,
  GhostNGram.check_neverHalts c3100M c3100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3100t_closed)⟩
noncomputable def c3101M : Machine 4 := unpackMachine4 11585907497
noncomputable def c3101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff00c10ff4ff000c033033c0cfc
noncomputable def c3101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f000c00f303cf0f
noncomputable def c3101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3101tl c3101tr
noncomputable def c3101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3101t⟩
theorem c3101tl_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tl.values = true := by
  decide +kernel
theorem c3101tr_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tr.values = true := by
  decide +kernel
theorem c3101t_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3101tl c3101tr (by decide +kernel) c3101tl_closed c3101tr_closed
noncomputable def c3101 : VerifiedNonhalting4 := ⟨c3101M,
  GhostNGram.check_neverHalts c3101M c3101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3101t_closed)⟩
noncomputable def c3102M : Machine 4 := unpackMachine4 11649907497
noncomputable def c3102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc103f4ffc000430133c0ff000c0c303cc0cfc
noncomputable def c3102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0f000c00f00c83320fc8c0f
noncomputable def c3102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3102tl c3102tr
noncomputable def c3102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3102t⟩
theorem c3102tl_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tl.values = true := by
  decide +kernel
theorem c3102tr_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tr.values = true := by
  decide +kernel
theorem c3102t_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3102tl c3102tr (by decide +kernel) c3102tl_closed c3102tr_closed
noncomputable def c3102 : VerifiedNonhalting4 := ⟨c3102M,
  GhostNGram.check_neverHalts c3102M c3102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3102t_closed)⟩
noncomputable def c3103M : Machine 4 := unpackMachine4 11713907497
noncomputable def c3103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03040fd33c0ff000c0c303cc0cfc
noncomputable def c3103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f0cc83f2000fc0f
noncomputable def c3103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3103tl c3103tr
noncomputable def c3103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3103t⟩
theorem c3103tl_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tl.values = true := by
  decide +kernel
theorem c3103tr_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tr.values = true := by
  decide +kernel
theorem c3103t_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3103tl c3103tr (by decide +kernel) c3103tl_closed c3103tr_closed
noncomputable def c3103 : VerifiedNonhalting4 := ⟨c3103M,
  GhostNGram.check_neverHalts c3103M c3103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3103t_closed)⟩
noncomputable def c3104M : Machine 4 := unpackMachine4 11905907497
noncomputable def c3104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10ff4cfc00c0cf03fc0ffc
noncomputable def c3104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f000c00f303cf0f
noncomputable def c3104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3104tl c3104tr
noncomputable def c3104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3104t⟩
theorem c3104tl_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tl.values = true := by
  decide +kernel
theorem c3104tr_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tr.values = true := by
  decide +kernel
theorem c3104t_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3104tl c3104tr (by decide +kernel) c3104tl_closed c3104tr_closed
noncomputable def c3104 : VerifiedNonhalting4 := ⟨c3104M,
  GhostNGram.check_neverHalts c3104M c3104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3104t_closed)⟩
noncomputable def c3105M : Machine 4 := unpackMachine4 11969907497
noncomputable def c3105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd0ff4ffc00040c133c0ff000c0c303cc0cfc
noncomputable def c3105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f0cc83f2000fc0f
noncomputable def c3105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3105tl c3105tr
noncomputable def c3105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3105t⟩
theorem c3105tl_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tl.values = true := by
  decide +kernel
theorem c3105tr_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tr.values = true := by
  decide +kernel
theorem c3105t_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3105tl c3105tr (by decide +kernel) c3105tl_closed c3105tr_closed
noncomputable def c3105 : VerifiedNonhalting4 := ⟨c3105M,
  GhostNGram.check_neverHalts c3105M c3105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3105t_closed)⟩
noncomputable def c3106M : Machine 4 := unpackMachine4 12033907497
noncomputable def c3106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03040fd33c0ff000c0c303cc0cfc
noncomputable def c3106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f0cc83f2000fc0f
noncomputable def c3106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3106tl c3106tr
noncomputable def c3106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3106t⟩
theorem c3106tl_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tl.values = true := by
  decide +kernel
theorem c3106tr_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tr.values = true := by
  decide +kernel
theorem c3106t_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3106tl c3106tr (by decide +kernel) c3106tl_closed c3106tr_closed
noncomputable def c3106 : VerifiedNonhalting4 := ⟨c3106M,
  GhostNGram.check_neverHalts c3106M c3106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3106t_closed)⟩
noncomputable def c3107M : Machine 4 := unpackMachine4 12225907497
noncomputable def c3107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03040fd33c0ff000c0c303cc0cfc
noncomputable def c3107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f0fc8033003fc0f
noncomputable def c3107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3107tl c3107tr
noncomputable def c3107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3107t⟩
theorem c3107tl_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tl.values = true := by
  decide +kernel
theorem c3107tr_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tr.values = true := by
  decide +kernel
theorem c3107t_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3107tl c3107tr (by decide +kernel) c3107tl_closed c3107tr_closed
noncomputable def c3107 : VerifiedNonhalting4 := ⟨c3107M,
  GhostNGram.check_neverHalts c3107M c3107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3107t_closed)⟩
noncomputable def c3108M : Machine 4 := unpackMachine4 12545907497
noncomputable def c3108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3ff00c10f04ff000c00f033c0cfc
noncomputable def c3108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f0fc8033003fc0f
noncomputable def c3108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3108tl c3108tr
noncomputable def c3108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3108t⟩
theorem c3108tl_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108tl.values = true := by
  decide +kernel
theorem c3108tr_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108tr.values = true := by
  decide +kernel
theorem c3108t_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3108tl c3108tr (by decide +kernel) c3108tl_closed c3108tr_closed
noncomputable def c3108 : VerifiedNonhalting4 := ⟨c3108M,
  GhostNGram.check_neverHalts c3108M c3108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3108t_closed)⟩
noncomputable def c3109M : Machine 4 := unpackMachine4 12609907497
noncomputable def c3109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10ff4cfc00c0cf03fc0ffc
noncomputable def c3109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f00cc00f303cf0f
noncomputable def c3109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3109tl c3109tr
noncomputable def c3109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3109t⟩
theorem c3109tl_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109tl.values = true := by
  decide +kernel
theorem c3109tr_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109tr.values = true := by
  decide +kernel
theorem c3109t_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3109tl c3109tr (by decide +kernel) c3109tl_closed c3109tr_closed
noncomputable def c3109 : VerifiedNonhalting4 := ⟨c3109M,
  GhostNGram.check_neverHalts c3109M c3109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3109t_closed)⟩
noncomputable def c3110M : Machine 4 := unpackMachine4 14337907497
noncomputable def c3110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3fd00cc803fd0030700c1c0ff433fcccff330f0000c030f0fc0f3f3fc
noncomputable def c3110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ffc000fc003fc00cfff2fffcb0ff2f0cc80ff2f3fc80003
noncomputable def c3110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c3110tl c3110tr
noncomputable def c3110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3110t⟩
theorem c3110tl_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tl.values = true := by
  decide +kernel
theorem c3110tr_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tr.values = true := by
  decide +kernel
theorem c3110t_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c3110tl c3110tr (by decide +kernel) c3110tl_closed c3110tr_closed
noncomputable def c3110 : VerifiedNonhalting4 := ⟨c3110M,
  GhostNGram.check_neverHalts c3110M c3110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3110t_closed)⟩
noncomputable def c3111M : Machine 4 := unpackMachine4 14465907497
noncomputable def c3111t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0033c3fc03fd00cc80ff2fc0f033fc000c030f03c0f000c1
noncomputable def c3111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3111t⟩
theorem c3111t_closed : every (GhostNGram.checkLocal c3111M c3111S 2) c3111t.values = true := by
  decide +kernel
noncomputable def c3111 : VerifiedNonhalting4 := ⟨c3111M,
  GhostNGram.check_neverHalts c3111M c3111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3111t_closed)⟩
noncomputable def c3112M : Machine 4 := unpackMachine4 14977907497
noncomputable def c3112t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fc033203fcbf0330cff000c1000c030f0fc0f003fd
noncomputable def c3112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3112t⟩
theorem c3112t_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112t.values = true := by
  decide +kernel
noncomputable def c3112 : VerifiedNonhalting4 := ⟨c3112M,
  GhostNGram.check_neverHalts c3112M c3112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3112t_closed)⟩
noncomputable def c3113M : Machine 4 := unpackMachine4 15297907497
noncomputable def c3113t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fc033203fcbf0330cff000c1000c030f0fc0f003fd
noncomputable def c3113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3113t⟩
theorem c3113t_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113t.values = true := by
  decide +kernel
noncomputable def c3113 : VerifiedNonhalting4 := ⟨c3113M,
  GhostNGram.check_neverHalts c3113M c3113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3113t_closed)⟩
noncomputable def c3114M : Machine 4 := unpackMachine4 15371507497
noncomputable def c3114tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf004cfcf3f0ffcf3c0ff000c0c3033c3ff0
noncomputable def c3114tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb3fd3ff7ffdc3f7cfdc307c3d03f43fd
noncomputable def c3114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3114tll c3114tlr
noncomputable def c3114trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03bff2003b00e0fcb3f2ccc8f32fcc8ff2
noncomputable def c3114trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffffcef0ffcff0f3b3cec338ccef338fce
noncomputable def c3114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3114trl c3114trr
noncomputable def c3114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3114tl c3114tr
noncomputable def c3114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3114t⟩
theorem c3114tll_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tll.values = true := by
  decide +kernel
theorem c3114tlr_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tlr.values = true := by
  decide +kernel
theorem c3114tl_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3114tll c3114tlr (by decide +kernel) c3114tll_closed c3114tlr_closed
theorem c3114trl_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114trl.values = true := by
  decide +kernel
theorem c3114trr_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114trr.values = true := by
  decide +kernel
theorem c3114tr_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3114trl c3114trr (by decide +kernel) c3114trl_closed c3114trr_closed
theorem c3114t_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3114tl c3114tr (by decide +kernel) c3114tl_closed c3114tr_closed
noncomputable def c3114 : VerifiedNonhalting4 := ⟨c3114M,
  GhostNGram.check_neverHalts c3114M c3114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3114t_closed)⟩
noncomputable def c3115M : Machine 4 := unpackMachine4 15384307497
noncomputable def c3115tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc010f3f033fcfc0043cf0000c033300c3c030fc
noncomputable def c3115tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333dfc0f43c3dff0f7fcc1fcc0400c1fc304303d
noncomputable def c3115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c3115tll c3115tlr
noncomputable def c3115trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30e03fc8f00e3f0380332033f403fd030c803f2
noncomputable def c3115trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3fcf33f3c3fcf03f3c3380cce3f338fc3f
noncomputable def c3115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c3115trl c3115trr
noncomputable def c3115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c3115tl c3115tr
noncomputable def c3115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c3115t⟩
theorem c3115tll_closed : every (GhostNGram.checkLocal c3115M c3115S 2) c3115tll.values = true := by
  decide +kernel
theorem c3115tlr_closed : every (GhostNGram.checkLocal c3115M c3115S 2) c3115tlr.values = true := by
  decide +kernel
theorem c3115tl_closed : every (GhostNGram.checkLocal c3115M c3115S 2) c3115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c3115tll c3115tlr (by decide +kernel) c3115tll_closed c3115tlr_closed
theorem c3115trl_closed : every (GhostNGram.checkLocal c3115M c3115S 2) c3115trl.values = true := by
  decide +kernel
theorem c3115trr_closed : every (GhostNGram.checkLocal c3115M c3115S 2) c3115trr.values = true := by
  decide +kernel
theorem c3115tr_closed : every (GhostNGram.checkLocal c3115M c3115S 2) c3115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c3115trl c3115trr (by decide +kernel) c3115trl_closed c3115trr_closed
theorem c3115t_closed : every (GhostNGram.checkLocal c3115M c3115S 2) c3115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c3115tl c3115tr (by decide +kernel) c3115tl_closed c3115tr_closed
noncomputable def c3115 : VerifiedNonhalting4 := ⟨c3115M,
  GhostNGram.check_neverHalts c3115M c3115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3115t_closed)⟩
noncomputable def c3116M : Machine 4 := unpackMachine4 15387507497
noncomputable def c3116tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf004cfc3ff0cf000c0c303cc0ff0
noncomputable def c3116tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fdf3f7c3d0307cc1ff07f3d
noncomputable def c3116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c3116tll c3116tlr
noncomputable def c3116trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3bc0e0c3800e00c83320fc8c0e
noncomputable def c3116trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fffce333bcce3f3bc3f
noncomputable def c3116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c3116trl c3116trr
noncomputable def c3116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3116tl c3116tr
noncomputable def c3116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3116t⟩
theorem c3116tll_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tll.values = true := by
  decide +kernel
theorem c3116tlr_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tlr.values = true := by
  decide +kernel
theorem c3116tl_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c3116tll c3116tlr (by decide +kernel) c3116tll_closed c3116tlr_closed
theorem c3116trl_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116trl.values = true := by
  decide +kernel
theorem c3116trr_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116trr.values = true := by
  decide +kernel
theorem c3116tr_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c3116trl c3116trr (by decide +kernel) c3116trl_closed c3116trr_closed
theorem c3116t_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3116tl c3116tr (by decide +kernel) c3116tl_closed c3116tr_closed
noncomputable def c3116 : VerifiedNonhalting4 := ⟨c3116M,
  GhostNGram.check_neverHalts c3116M c3116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3116t_closed)⟩
noncomputable def c3117M : Machine 4 := unpackMachine4 15400307497
noncomputable def c3117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdfff40c1f0f7cfd33f0ffc00c0cf03fc3c01
noncomputable def c3117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcff33fbcfe0fc8c3ef0f8ffe
noncomputable def c3117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3117tl c3117tr
noncomputable def c3117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3117t⟩
theorem c3117tl_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117tl.values = true := by
  decide +kernel
theorem c3117tr_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117tr.values = true := by
  decide +kernel
theorem c3117t_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3117tl c3117tr (by decide +kernel) c3117tl_closed c3117tr_closed
noncomputable def c3117 : VerifiedNonhalting4 := ⟨c3117M,
  GhostNGram.check_neverHalts c3117M c3117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3117t_closed)⟩
noncomputable def c3118M : Machine 4 := unpackMachine4 15403507497
noncomputable def c3118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdfff4cfd0307c3df3f4cfc3ff0cf000c3c303fc3c01
noncomputable def c3118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ffbffef0fccfef3f8c3e0cc83f2f0f83fe
noncomputable def c3118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3118tl c3118tr
noncomputable def c3118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3118t⟩
theorem c3118tl_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tl.values = true := by
  decide +kernel
theorem c3118tr_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tr.values = true := by
  decide +kernel
theorem c3118t_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3118tl c3118tr (by decide +kernel) c3118tl_closed c3118tr_closed
noncomputable def c3118 : VerifiedNonhalting4 := ⟨c3118M,
  GhostNGram.check_neverHalts c3118M c3118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3118t_closed)⟩
noncomputable def c3119M : Machine 4 := unpackMachine4 15413107497
noncomputable def c3119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd0307ffcf007c3d0ff0cfcf3f0ff000c0cf003f0ffc
noncomputable def c3119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcff3ff8cfef3f8c3e0cc83f2f0fbffe
noncomputable def c3119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3119tl c3119tr
noncomputable def c3119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3119t⟩
theorem c3119tl_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tl.values = true := by
  decide +kernel
theorem c3119tr_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tr.values = true := by
  decide +kernel
theorem c3119t_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3119tl c3119tr (by decide +kernel) c3119tl_closed c3119tr_closed
noncomputable def c3119 : VerifiedNonhalting4 := ⟨c3119M,
  GhostNGram.check_neverHalts c3119M c3119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3119t_closed)⟩
noncomputable def c3120M : Machine 4 := unpackMachine4 15416307497
noncomputable def c3120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff40fd0f07c3d33f4ffcf004ff000c0cf033f00c1
noncomputable def c3120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffffe0ff8ffef0ffc3e33f83f2fff433230fbcfe
noncomputable def c3120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3120tl c3120tr
noncomputable def c3120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3120t⟩
theorem c3120tl_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tl.values = true := by
  decide +kernel
theorem c3120tr_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tr.values = true := by
  decide +kernel
theorem c3120t_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3120tl c3120tr (by decide +kernel) c3120tl_closed c3120tr_closed
noncomputable def c3120 : VerifiedNonhalting4 := ⟨c3120M,
  GhostNGram.check_neverHalts c3120M c3120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3120t_closed)⟩
noncomputable def c3121M : Machine 4 := unpackMachine4 15419507497
noncomputable def c3121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff4332f0f7cfd0ff4ffcf004ff000c0cf033f00c1
noncomputable def c3121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffefffbc3f33fbcfe30fbc3e03f83fe
noncomputable def c3121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3121tl c3121tr
noncomputable def c3121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3121t⟩
theorem c3121tl_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121tl.values = true := by
  decide +kernel
theorem c3121tr_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121tr.values = true := by
  decide +kernel
theorem c3121t_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3121tl c3121tr (by decide +kernel) c3121tl_closed c3121tr_closed
noncomputable def c3121 : VerifiedNonhalting4 := ⟨c3121M,
  GhostNGram.check_neverHalts c3121M c3121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3121t_closed)⟩
noncomputable def c3122M : Machine 4 := unpackMachine4 16645107497
noncomputable def c3122tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xd3350000364f000070000cd1051950000364f195c8000003000000000000c0192c700000300ccb1c00000c033dc800000300
noncomputable def c3122tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1d9a9fee5e6139de90dfee570e77d00003cdf000077fb971680001fb97164f0766a0000df48d33a800037d219de90dfee570
noncomputable def c3122tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30068136252) c3122tlll c3122tllr
noncomputable def c3122tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0xab9ddfee586979df40dfedc991d9ddfee5869400007fb95a411d95c000348874cf70000d221677d037fb7264000000334f1d5192c00033c774ccb0000cf1d677d000dfcfb37d260037fb88007b800dfee2000100dfee5b000000000310040000ee5c4f1d
noncomputable def c3122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 754722386049412) c3122tll c3122tlr
noncomputable def c3122trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3b95a1c0800000cd3c702000025c4f1c0b4ccb00000702df4cc00df8aa400070dfeecb95192c00001c08000000310702
noncomputable def c3122trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1d9dc37fbd25801d90034aa5e0001c37e2b99b35190033d42ed33dc0000203800007fbb101e6546400cf50bb7d330033d42e
noncomputable def c3122trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 130116034234382) c3122trll c3122trlr
noncomputable def c3122trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x765fee5df1d9ab90dfef797e6ae437fbde5c01d90000d737cd46400002c3f7d3300000b0fdf4cc0003ddfeae770037f4ee66ae7b961ab7b9ab9ee586adedf4cc00d2ab7b9df40df8a6ce1d9ddfedca74aae777fb729d200767b961ab79951900000b0f
noncomputable def c3122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 455146508691150) c3122trl c3122trr
noncomputable def c3122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2031523193513) c3122tl c3122tr
noncomputable def c3122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x37fbee5c5fee50037c00cd0000c0000), (unpackWindows 20 3 6 0xe6ae59ab9ab9df4cf71d9df9df4677d37d33ab9a8766acd4659519007647657d33514654d332d464b0001c0000), c3122t⟩
theorem c3122tlll_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tlll.values = true := by
  decide +kernel
theorem c3122tllr_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tllr.values = true := by
  decide +kernel
theorem c3122tll_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30068136252) c3122tlll c3122tllr (by decide +kernel) c3122tlll_closed c3122tllr_closed
theorem c3122tlr_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tlr.values = true := by
  decide +kernel
theorem c3122tl_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 754722386049412) c3122tll c3122tlr (by decide +kernel) c3122tll_closed c3122tlr_closed
theorem c3122trll_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122trll.values = true := by
  decide +kernel
theorem c3122trlr_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122trlr.values = true := by
  decide +kernel
theorem c3122trl_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 130116034234382) c3122trll c3122trlr (by decide +kernel) c3122trll_closed c3122trlr_closed
theorem c3122trr_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122trr.values = true := by
  decide +kernel
theorem c3122tr_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 455146508691150) c3122trl c3122trr (by decide +kernel) c3122trl_closed c3122trr_closed
theorem c3122t_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2031523193513) c3122tl c3122tr (by decide +kernel) c3122tl_closed c3122tr_closed
noncomputable def c3122 : VerifiedNonhalting4 := ⟨c3122M,
  GhostNGram.check_neverHalts c3122M c3122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3122t_closed)⟩
noncomputable def c3123M : Machine 4 := unpackMachine4 16648307497
noncomputable def c3123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fd00ff7c0fd00304c0fd3c3f7f0fc0cff030f0000c3f0303c3f3c001
noncomputable def c3123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0fcf0ff0cf38f3cefcf3bf3f203fc833f2fc0c803323cfcbf00e
noncomputable def c3123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c3123tl c3123tr
noncomputable def c3123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3123t⟩
theorem c3123tl_closed : every (GhostNGram.checkLocal c3123M c3123S 2) c3123tl.values = true := by
  decide +kernel
theorem c3123tr_closed : every (GhostNGram.checkLocal c3123M c3123S 2) c3123tr.values = true := by
  decide +kernel
theorem c3123t_closed : every (GhostNGram.checkLocal c3123M c3123S 2) c3123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c3123tl c3123tr (by decide +kernel) c3123tl_closed c3123tr_closed
noncomputable def c3123 : VerifiedNonhalting4 := ⟨c3123M,
  GhostNGram.check_neverHalts c3123M c3123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3123t_closed)⟩
noncomputable def c3124M : Machine 4 := unpackMachine4 16651507497
noncomputable def c3124tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3ff033f3cfc33c3cf000c0c30f0c0ff0
noncomputable def c3124tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb3fd3ff7ffd33f7cfdc3040fdc3f43fd
noncomputable def c3124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3124tll c3124tlr
noncomputable def c3124trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03b3f23fcbff23ccbf32f0c8332ccc83f2
noncomputable def c3124trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffffcef0ffcff0f3b3ce033b0cef338fce
noncomputable def c3124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3124trl c3124trr
noncomputable def c3124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3124tl c3124tr
noncomputable def c3124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3124t⟩
theorem c3124tll_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tll.values = true := by
  decide +kernel
theorem c3124tlr_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tlr.values = true := by
  decide +kernel
theorem c3124tl_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3124tll c3124tlr (by decide +kernel) c3124tll_closed c3124tlr_closed
theorem c3124trl_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124trl.values = true := by
  decide +kernel
theorem c3124trr_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124trr.values = true := by
  decide +kernel
theorem c3124tr_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3124trl c3124trr (by decide +kernel) c3124trl_closed c3124trr_closed
theorem c3124t_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3124tl c3124tr (by decide +kernel) c3124tl_closed c3124tr_closed
noncomputable def c3124 : VerifiedNonhalting4 := ⟨c3124M,
  GhostNGram.check_neverHalts c3124M c3124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3124t_closed)⟩
noncomputable def c3125M : Machine 4 := unpackMachine4 16667507497
noncomputable def c3125tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x643823c56045e794f15de779e5000001be6762bccef3be80000000c804000699799d8af20022fa0003a34cbd0000f3d32f40003806f8cc000000006000038003790000fa65e3322bca2f3be8
noncomputable def c3125tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x78cf4c5df01e2000d6fc078a34c5df000e0469918f15811acb23c5779eb2c8003de7a64601e28bcf4b80004f4ca1e01e200234b8f15800040e0000cbcce08000699438200008d32878078cef3d2e
noncomputable def c3125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14627714) c3125tl c3125tr
noncomputable def c3125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5e7a023579df4cb81179de68bcc037cf4c469800200018000), (unpackWindows 4 3 5 0x1e278ac0038000), c3125t⟩
theorem c3125tl_closed : every (GhostNGram.checkLocal c3125M c3125S 2) c3125tl.values = true := by
  decide +kernel
theorem c3125tr_closed : every (GhostNGram.checkLocal c3125M c3125S 2) c3125tr.values = true := by
  decide +kernel
theorem c3125t_closed : every (GhostNGram.checkLocal c3125M c3125S 2) c3125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14627714) c3125tl c3125tr (by decide +kernel) c3125tl_closed c3125tr_closed
noncomputable def c3125 : VerifiedNonhalting4 := ⟨c3125M,
  GhostNGram.check_neverHalts c3125M c3125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3125t_closed)⟩
noncomputable def c3126M : Machine 4 := unpackMachine4 16670707497
noncomputable def c3126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3320cfc803fd3c3f7f0fdfc0cbf0fc0cff030f0000c3f0303c3f000c1
noncomputable def c3126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3f3c3fc3f3ffc0fc0f3f3fcfcf3cefcf3bf00efcfc80ff20cf38f03f
noncomputable def c3126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c3126tl c3126tr
noncomputable def c3126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3126t⟩
theorem c3126tl_closed : every (GhostNGram.checkLocal c3126M c3126S 2) c3126tl.values = true := by
  decide +kernel
theorem c3126tr_closed : every (GhostNGram.checkLocal c3126M c3126S 2) c3126tr.values = true := by
  decide +kernel
theorem c3126t_closed : every (GhostNGram.checkLocal c3126M c3126S 2) c3126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c3126tl c3126tr (by decide +kernel) c3126tl_closed c3126tr_closed
noncomputable def c3126 : VerifiedNonhalting4 := ⟨c3126M,
  GhostNGram.check_neverHalts c3126M c3126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3126t_closed)⟩
noncomputable def c3127M : Machine 4 := unpackMachine4 16677107497
noncomputable def c3127tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fd0cff000c13c3f4f0fc000c3f0300c3c3f0fc
noncomputable def c3127tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff3cffbf3fefc0fff03efc0c8033203fc833fe
noncomputable def c3127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3127tl c3127tr
noncomputable def c3127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3127t⟩
theorem c3127tl_closed : every (GhostNGram.checkLocal c3127M c3127S 2) c3127tl.values = true := by
  decide +kernel
theorem c3127tr_closed : every (GhostNGram.checkLocal c3127M c3127S 2) c3127tr.values = true := by
  decide +kernel
theorem c3127t_closed : every (GhostNGram.checkLocal c3127M c3127S 2) c3127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3127tl c3127tr (by decide +kernel) c3127tl_closed c3127tr_closed
noncomputable def c3127 : VerifiedNonhalting4 := ⟨c3127M,
  GhostNGram.check_neverHalts c3127M c3127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3127t_closed)⟩
noncomputable def c3128M : Machine 4 := unpackMachine4 16680307497
noncomputable def c3128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfd0307c3df3f4cfc3ff0cf000c3c303fc3c01
noncomputable def c3128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffffe0ff8ffef0ffc3e33f83f2f0c833230fbcfe
noncomputable def c3128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3128tl c3128tr
noncomputable def c3128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3128t⟩
theorem c3128tl_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128tl.values = true := by
  decide +kernel
theorem c3128tr_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128tr.values = true := by
  decide +kernel
theorem c3128t_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3128tl c3128tr (by decide +kernel) c3128tl_closed c3128tr_closed
noncomputable def c3128 : VerifiedNonhalting4 := ⟨c3128M,
  GhostNGram.check_neverHalts c3128M c3128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3128t_closed)⟩
noncomputable def c3129M : Machine 4 := unpackMachine4 16683507497
noncomputable def c3129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdf0c80c133f7cfd3fc0cfc00c3c3033c0ffc
noncomputable def c3129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff3f83fe0fcbc3e33f8ffe
noncomputable def c3129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3129tl c3129tr
noncomputable def c3129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3129t⟩
theorem c3129tl_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tl.values = true := by
  decide +kernel
theorem c3129tr_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tr.values = true := by
  decide +kernel
theorem c3129t_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3129tl c3129tr (by decide +kernel) c3129tl_closed c3129tr_closed
noncomputable def c3129 : VerifiedNonhalting4 := ⟨c3129M,
  GhostNGram.check_neverHalts c3129M c3129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3129t_closed)⟩
noncomputable def c3130M : Machine 4 := unpackMachine4 16693107497
noncomputable def c3130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd0304ffcfff03c1f3f0ff033f0cf000c3c300fc03fc
noncomputable def c3130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffffbc3ff3ffcfe0ff83f2f0c8332f0f8ffe
noncomputable def c3130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3130tl c3130tr
noncomputable def c3130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3130t⟩
theorem c3130tl_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130tl.values = true := by
  decide +kernel
theorem c3130tr_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130tr.values = true := by
  decide +kernel
theorem c3130t_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3130tl c3130tr (by decide +kernel) c3130tl_closed c3130tr_closed
noncomputable def c3130 : VerifiedNonhalting4 := ⟨c3130M,
  GhostNGram.check_neverHalts c3130M c3130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3130t_closed)⟩
noncomputable def c3131M : Machine 4 := unpackMachine4 16696307497
noncomputable def c3131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd0f04cfdf3f4cfc3ff0cf000c3c303fc00c1
noncomputable def c3131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffefffbc3ff0fbcfef0c83320fc83fe
noncomputable def c3131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3131tl c3131tr
noncomputable def c3131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3131t⟩
theorem c3131tl_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131tl.values = true := by
  decide +kernel
theorem c3131tr_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131tr.values = true := by
  decide +kernel
theorem c3131t_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3131tl c3131tr (by decide +kernel) c3131tl_closed c3131tr_closed
noncomputable def c3131 : VerifiedNonhalting4 := ⟨c3131M,
  GhostNGram.check_neverHalts c3131M c3131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3131t_closed)⟩
noncomputable def c3132M : Machine 4 := unpackMachine4 16699507497
noncomputable def c3132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdf0c80c133f7cfd3fc0cfc00c3c3033c0ffc
noncomputable def c3132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff3f83fe0fcbc3e33f8ffe
noncomputable def c3132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3132tl c3132tr
noncomputable def c3132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3132t⟩
theorem c3132tl_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132tl.values = true := by
  decide +kernel
theorem c3132tr_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132tr.values = true := by
  decide +kernel
theorem c3132t_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3132tl c3132tr (by decide +kernel) c3132tl_closed c3132tr_closed
noncomputable def c3132 : VerifiedNonhalting4 := ⟨c3132M,
  GhostNGram.check_neverHalts c3132M c3132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3132t_closed)⟩
noncomputable def c3133M : Machine 4 := unpackMachine4 16702707497
noncomputable def c3133t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff00cc80ff2fc0f800c1000c030f00cff003fd
noncomputable def c3133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3133t⟩
theorem c3133t_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133t.values = true := by
  decide +kernel
noncomputable def c3133 : VerifiedNonhalting4 := ⟨c3133M,
  GhostNGram.check_neverHalts c3133M c3133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3133t_closed)⟩
noncomputable def c3134M : Machine 4 := unpackMachine4 18113907497
noncomputable def c3134t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3fff003fc0fff3f200cc8f3f203fc803fd00307c0fdfc3f00030cc0c030f00cff3c032
noncomputable def c3134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3134t⟩
theorem c3134t_closed : every (GhostNGram.checkLocal c3134M c3134S 2) c3134t.values = true := by
  decide +kernel
noncomputable def c3134 : VerifiedNonhalting4 := ⟨c3134M,
  GhostNGram.check_neverHalts c3134M c3134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3134t_closed)⟩
noncomputable def c3135M : Machine 4 := unpackMachine4 20481907497
noncomputable def c3135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0cc83f2f0fcffc0304ff000c0cf033f03fd
noncomputable def c3135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3135t⟩
theorem c3135t_closed : every (GhostNGram.checkLocal c3135M c3135S 1) c3135t.values = true := by
  decide +kernel
noncomputable def c3135 : VerifiedNonhalting4 := ⟨c3135M,
  GhostNGram.check_neverHalts c3135M c3135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3135t_closed)⟩
noncomputable def c3136M : Machine 4 := unpackMachine4 21765107497
noncomputable def c3136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffc03040fd03f0cfc00c0cf03fc03fc
noncomputable def c3136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0f38c3f3ff43320fcbc3f
noncomputable def c3136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3136tl c3136tr
noncomputable def c3136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3136t⟩
theorem c3136tl_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136tl.values = true := by
  decide +kernel
theorem c3136tr_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136tr.values = true := by
  decide +kernel
theorem c3136t_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3136tl c3136tr (by decide +kernel) c3136tl_closed c3136tr_closed
noncomputable def c3136 : VerifiedNonhalting4 := ⟨c3136M,
  GhostNGram.check_neverHalts c3136M c3136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3136t_closed)⟩
noncomputable def c3137M : Machine 4 := unpackMachine4 21768307497
noncomputable def c3137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fc3f23ff43320f38cfd03040fd33f003033c0ff03ff03fd
noncomputable def c3137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3137t⟩
theorem c3137t_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137t.values = true := by
  decide +kernel
noncomputable def c3137 : VerifiedNonhalting4 := ⟨c3137M,
  GhostNGram.check_neverHalts c3137M c3137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3137t_closed)⟩
noncomputable def c3138M : Machine 4 := unpackMachine4 21771507497
noncomputable def c3138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40c103f4cfd3fc0cfc00c0c3033c0ffc
noncomputable def c3138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0f3bc3ff3fc00e00c83320fc80ce
noncomputable def c3138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3138tl c3138tr
noncomputable def c3138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3138t⟩
theorem c3138tl_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tl.values = true := by
  decide +kernel
theorem c3138tr_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tr.values = true := by
  decide +kernel
theorem c3138t_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3138tl c3138tr (by decide +kernel) c3138tl_closed c3138tr_closed
noncomputable def c3138 : VerifiedNonhalting4 := ⟨c3138M,
  GhostNGram.check_neverHalts c3138M c3138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3138t_closed)⟩
noncomputable def c3139M : Machine 4 := unpackMachine4 21774707497
noncomputable def c3139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03043c133f4cfc00c0cf03fc0ffc
noncomputable def c3139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fffc3f0cc83f20f380ff
noncomputable def c3139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3139tl c3139tr
noncomputable def c3139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3139t⟩
theorem c3139tl_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139tl.values = true := by
  decide +kernel
theorem c3139tr_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139tr.values = true := by
  decide +kernel
theorem c3139t_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3139tl c3139tr (by decide +kernel) c3139tl_closed c3139tr_closed
noncomputable def c3139 : VerifiedNonhalting4 := ⟨c3139M,
  GhostNGram.check_neverHalts c3139M c3139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3139t_closed)⟩
noncomputable def c3140M : Machine 4 := unpackMachine4 21781107497
noncomputable def c3140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4ffc0304ff000c033033c0cfc
noncomputable def c3140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc3ce3ff43320fcbc3f
noncomputable def c3140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3140tl c3140tr
noncomputable def c3140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3140t⟩
theorem c3140tl_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140tl.values = true := by
  decide +kernel
theorem c3140tr_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140tr.values = true := by
  decide +kernel
theorem c3140t_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3140tl c3140tr (by decide +kernel) c3140tl_closed c3140tr_closed
noncomputable def c3140 : VerifiedNonhalting4 := ⟨c3140M,
  GhostNGram.check_neverHalts c3140M c3140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3140t_closed)⟩
noncomputable def c3141M : Machine 4 := unpackMachine4 21784307497
noncomputable def c3141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4ffc0c040c133c0ff000c0c303cc0cfc
noncomputable def c3141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcff0cc83f20ff4ffd00c83ce
noncomputable def c3141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3141tl c3141tr
noncomputable def c3141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3141t⟩
theorem c3141tl_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141tl.values = true := by
  decide +kernel
theorem c3141tr_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141tr.values = true := by
  decide +kernel
theorem c3141t_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3141tl c3141tr (by decide +kernel) c3141tl_closed c3141tr_closed
noncomputable def c3141 : VerifiedNonhalting4 := ⟨c3141M,
  GhostNGram.check_neverHalts c3141M c3141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3141t_closed)⟩
noncomputable def c3142M : Machine 4 := unpackMachine4 21787507497
noncomputable def c3142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0fc8ffd0cc83ce33f4ffc0304ff000c0cf033f03fd
noncomputable def c3142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3142t⟩
theorem c3142t_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142t.values = true := by
  decide +kernel
noncomputable def c3142 : VerifiedNonhalting4 := ⟨c3142M,
  GhostNGram.check_neverHalts c3142M c3142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3142t_closed)⟩
noncomputable def c3143M : Machine 4 := unpackMachine4 21797107497
noncomputable def c3143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0fc8ffd0cc83fe33f4ffc0304ff000c0cf033f03fd
noncomputable def c3143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3143t⟩
theorem c3143t_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143t.values = true := by
  decide +kernel
noncomputable def c3143 : VerifiedNonhalting4 := ⟨c3143M,
  GhostNGram.check_neverHalts c3143M c3143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3143t_closed)⟩
noncomputable def c3144M : Machine 4 := unpackMachine4 21800307497
noncomputable def c3144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0fc8ffd0cc83fe33f4ffc0304ff000c0cf033f03fd
noncomputable def c3144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3144t⟩
theorem c3144t_closed : every (GhostNGram.checkLocal c3144M c3144S 1) c3144t.values = true := by
  decide +kernel
noncomputable def c3144 : VerifiedNonhalting4 := ⟨c3144M,
  GhostNGram.check_neverHalts c3144M c3144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3144t_closed)⟩
noncomputable def c3145M : Machine 4 := unpackMachine4 21803507497
noncomputable def c3145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff4cfc3ff0cf000c3c303fc00c1
noncomputable def c3145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffefffbc3f33fbcfe0cc83f2f0f83fe
noncomputable def c3145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3145tl c3145tr
noncomputable def c3145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3145t⟩
theorem c3145tl_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145tl.values = true := by
  decide +kernel
theorem c3145tr_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145tr.values = true := by
  decide +kernel
theorem c3145t_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3145tl c3145tr (by decide +kernel) c3145tl_closed c3145tr_closed
noncomputable def c3145 : VerifiedNonhalting4 := ⟨c3145M,
  GhostNGram.check_neverHalts c3145M c3145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3145t_closed)⟩
noncomputable def c3146M : Machine 4 := unpackMachine4 21806707497
noncomputable def c3146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c133f4cfc00c0cf03fc0ffc
noncomputable def c3146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0cc83f20ff8cff
noncomputable def c3146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3146tl c3146tr
noncomputable def c3146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3146t⟩
theorem c3146tl_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146tl.values = true := by
  decide +kernel
theorem c3146tr_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146tr.values = true := by
  decide +kernel
theorem c3146t_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3146tl c3146tr (by decide +kernel) c3146tl_closed c3146tr_closed
noncomputable def c3146 : VerifiedNonhalting4 := ⟨c3146M,
  GhostNGram.check_neverHalts c3146M c3146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3146t_closed)⟩
noncomputable def c3147M : Machine 4 := unpackMachine4 21813107497
noncomputable def c3147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04ffc0304ff000c0cf00fc0cfc
noncomputable def c3147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3f20ff4ffd0cc83fe
noncomputable def c3147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3147tl c3147tr
noncomputable def c3147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3147t⟩
theorem c3147tl_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147tl.values = true := by
  decide +kernel
theorem c3147tr_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147tr.values = true := by
  decide +kernel
theorem c3147t_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3147tl c3147tr (by decide +kernel) c3147tl_closed c3147tr_closed
noncomputable def c3147 : VerifiedNonhalting4 := ⟨c3147M,
  GhostNGram.check_neverHalts c3147M c3147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3147t_closed)⟩
noncomputable def c3148M : Machine 4 := unpackMachine4 21816307497
noncomputable def c3148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fc3f23ff43320ff8cfd03043c133f003033c0ff03ff03fd
noncomputable def c3148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3148t⟩
theorem c3148t_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148t.values = true := by
  decide +kernel
noncomputable def c3148 : VerifiedNonhalting4 := ⟨c3148M,
  GhostNGram.check_neverHalts c3148M c3148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3148t_closed)⟩
noncomputable def c3149M : Machine 4 := unpackMachine4 21819507497
noncomputable def c3149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0fc8ffd0cc83fe33f4ffc0304ff000c0cf033f03fd
noncomputable def c3149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3149t⟩
theorem c3149t_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149t.values = true := by
  decide +kernel
noncomputable def c3149 : VerifiedNonhalting4 := ⟨c3149M,
  GhostNGram.check_neverHalts c3149M c3149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3149t_closed)⟩
noncomputable def c3150M : Machine 4 := unpackMachine4 23051507497
noncomputable def c3150tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff0cfcf3f0ffcf3c0ff000c0c3033c3ff0
noncomputable def c3150tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff7ffd00c83fdc3040fdc3f73fd
noncomputable def c3150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3150tll c3150tlr
noncomputable def c3150trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xceffc800ec03b3f23ccbf320fc8ff2
noncomputable def c3150trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffff3bc3ff3ff3ce333bcce0f38fce
noncomputable def c3150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c3150trl c3150trr
noncomputable def c3150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3150tl c3150tr
noncomputable def c3150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3150t⟩
theorem c3150tll_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tll.values = true := by
  decide +kernel
theorem c3150tlr_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tlr.values = true := by
  decide +kernel
theorem c3150tl_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3150tll c3150tlr (by decide +kernel) c3150tll_closed c3150tlr_closed
theorem c3150trl_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150trl.values = true := by
  decide +kernel
theorem c3150trr_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150trr.values = true := by
  decide +kernel
theorem c3150tr_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c3150trl c3150trr (by decide +kernel) c3150trl_closed c3150trr_closed
theorem c3150t_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3150tl c3150tr (by decide +kernel) c3150tl_closed c3150tr_closed
noncomputable def c3150 : VerifiedNonhalting4 := ⟨c3150M,
  GhostNGram.check_neverHalts c3150M c3150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3150t_closed)⟩
noncomputable def c3151M : Machine 4 := unpackMachine4 23067507497
noncomputable def c3151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03040fd33c0ff000c0c303cc0cfc
noncomputable def c3151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fccce0cc83f20c38fce
noncomputable def c3151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3151tl c3151tr
noncomputable def c3151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3151t⟩
theorem c3151tl_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tl.values = true := by
  decide +kernel
theorem c3151tr_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tr.values = true := by
  decide +kernel
theorem c3151t_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3151tl c3151tr (by decide +kernel) c3151tl_closed c3151tr_closed
noncomputable def c3151 : VerifiedNonhalting4 := ⟨c3151M,
  GhostNGram.check_neverHalts c3151M c3151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3151t_closed)⟩
noncomputable def c3152M : Machine 4 := unpackMachine4 23080307497
noncomputable def c3152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c1f0f4cfc00c0cf03fc0ffc
noncomputable def c3152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccfefff43320fc8ffe
noncomputable def c3152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3152tl c3152tr
noncomputable def c3152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3152t⟩
theorem c3152tl_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tl.values = true := by
  decide +kernel
theorem c3152tr_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tr.values = true := by
  decide +kernel
theorem c3152t_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3152tl c3152tr (by decide +kernel) c3152tl_closed c3152tr_closed
noncomputable def c3152 : VerifiedNonhalting4 := ⟨c3152M,
  GhostNGram.check_neverHalts c3152M c3152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3152t_closed)⟩
noncomputable def c3153M : Machine 4 := unpackMachine4 23083507497
noncomputable def c3153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdf0c80c133f7cfd3fc0cfc00c3c3033c0ffc
noncomputable def c3153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff3f83fe0fcbc3e33f8ffe
noncomputable def c3153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3153tl c3153tr
noncomputable def c3153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3153t⟩
theorem c3153tl_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153tl.values = true := by
  decide +kernel
theorem c3153tr_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153tr.values = true := by
  decide +kernel
theorem c3153t_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3153tl c3153tr (by decide +kernel) c3153tl_closed c3153tr_closed
noncomputable def c3153 : VerifiedNonhalting4 := ⟨c3153M,
  GhostNGram.check_neverHalts c3153M c3153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3153t_closed)⟩
noncomputable def c3154M : Machine 4 := unpackMachine4 23086707497
noncomputable def c3154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3ff83f233fbc3f0ff4ffc0304ff000c0cf033f0332
noncomputable def c3154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3154t⟩
theorem c3154t_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154t.values = true := by
  decide +kernel
noncomputable def c3154 : VerifiedNonhalting4 := ⟨c3154M,
  GhostNGram.check_neverHalts c3154M c3154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3154t_closed)⟩
noncomputable def c3155M : Machine 4 := unpackMachine4 23093107497
noncomputable def c3155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03043c13fc0cfc00c0cf00fc03fc
noncomputable def c3155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcffe0fc8cfe0ffbc3f
noncomputable def c3155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3155tl c3155tr
noncomputable def c3155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3155t⟩
theorem c3155tl_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155tl.values = true := by
  decide +kernel
theorem c3155tr_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155tr.values = true := by
  decide +kernel
theorem c3155t_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3155tl c3155tr (by decide +kernel) c3155tl_closed c3155tr_closed
noncomputable def c3155 : VerifiedNonhalting4 := ⟨c3155M,
  GhostNGram.check_neverHalts c3155M c3155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3155t_closed)⟩
noncomputable def c3156M : Machine 4 := unpackMachine4 23096307497
noncomputable def c3156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3ff83f233fbc3f0ff4ffc0304ff000c0cf033f0332
noncomputable def c3156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3156t⟩
theorem c3156t_closed : every (GhostNGram.checkLocal c3156M c3156S 1) c3156t.values = true := by
  decide +kernel
noncomputable def c3156 : VerifiedNonhalting4 := ⟨c3156M,
  GhostNGram.check_neverHalts c3156M c3156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3156t_closed)⟩
noncomputable def c3157M : Machine 4 := unpackMachine4 23099507497
noncomputable def c3157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0ff83f233f8ffe0ff4ffc0304ff000c0cf033f0332
noncomputable def c3157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3157t⟩
theorem c3157t_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157t.values = true := by
  decide +kernel
noncomputable def c3157 : VerifiedNonhalting4 := ⟨c3157M,
  GhostNGram.check_neverHalts c3157M c3157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3157t_closed)⟩
noncomputable def c3158M : Machine 4 := unpackMachine4 23102707497
noncomputable def c3158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3ff3ff83f233fbc3f0ff4ffc0304ff000c0cf033f0332
noncomputable def c3158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3158t⟩
theorem c3158t_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158t.values = true := by
  decide +kernel
noncomputable def c3158 : VerifiedNonhalting4 := ⟨c3158M,
  GhostNGram.check_neverHalts c3158M c3158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3158t_closed)⟩
noncomputable def c3159M : Machine 4 := unpackMachine4 24385907497
noncomputable def c3159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8ffc03043fd03f0cfc00c0cf03fc03fc
noncomputable def c3159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0f0cc3ff0fccff
noncomputable def c3159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3159tl c3159tr
noncomputable def c3159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3159t⟩
theorem c3159tl_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159tl.values = true := by
  decide +kernel
theorem c3159tr_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159tr.values = true := by
  decide +kernel
theorem c3159t_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3159tl c3159tr (by decide +kernel) c3159tl_closed c3159tr_closed
noncomputable def c3159 : VerifiedNonhalting4 := ⟨c3159M,
  GhostNGram.check_neverHalts c3159M c3159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3159t_closed)⟩
noncomputable def c3160M : Machine 4 := unpackMachine4 24449907497
noncomputable def c3160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c103f4cfc00c0cf03fc0ffc
noncomputable def c3160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fc83c3f0ffcff
noncomputable def c3160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3160tl c3160tr
noncomputable def c3160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3160t⟩
theorem c3160tl_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160tl.values = true := by
  decide +kernel
theorem c3160tr_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160tr.values = true := by
  decide +kernel
theorem c3160t_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3160tl c3160tr (by decide +kernel) c3160tl_closed c3160tr_closed
noncomputable def c3160 : VerifiedNonhalting4 := ⟨c3160M,
  GhostNGram.check_neverHalts c3160M c3160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3160t_closed)⟩
noncomputable def c3161M : Machine 4 := unpackMachine4 24705907497
noncomputable def c3161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff00c10ff4ff000c033033c0cfc
noncomputable def c3161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0fc3ffcffcff
noncomputable def c3161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3161tl c3161tr
noncomputable def c3161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3161t⟩
theorem c3161tl_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161tl.values = true := by
  decide +kernel
theorem c3161tr_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161tr.values = true := by
  decide +kernel
theorem c3161t_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3161tl c3161tr (by decide +kernel) c3161tl_closed c3161tr_closed
noncomputable def c3161 : VerifiedNonhalting4 := ⟨c3161M,
  GhostNGram.check_neverHalts c3161M c3161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3161t_closed)⟩
noncomputable def c3162M : Machine 4 := unpackMachine4 24769907497
noncomputable def c3162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd0ff4ffc0c040c133c0ff000c0c303cc0cfc
noncomputable def c3162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3f0cc83f20f0ccff
noncomputable def c3162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3162tl c3162tr
noncomputable def c3162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3162t⟩
theorem c3162tl_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tl.values = true := by
  decide +kernel
theorem c3162tr_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tr.values = true := by
  decide +kernel
theorem c3162t_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3162tl c3162tr (by decide +kernel) c3162tl_closed c3162tr_closed
noncomputable def c3162 : VerifiedNonhalting4 := ⟨c3162M,
  GhostNGram.check_neverHalts c3162M c3162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3162t_closed)⟩
noncomputable def c3163M : Machine 4 := unpackMachine4 24833907497
noncomputable def c3163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0f0fc3ff3fc33203043fd33f003033c0ff03ff03f2
noncomputable def c3163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3163t⟩
theorem c3163t_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163t.values = true := by
  decide +kernel
noncomputable def c3163 : VerifiedNonhalting4 := ⟨c3163M,
  GhostNGram.check_neverHalts c3163M c3163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3163t_closed)⟩
noncomputable def c3164M : Machine 4 := unpackMachine4 25025907497
noncomputable def c3164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fc33203043fd33f003033c0ff03ff03f2
noncomputable def c3164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3164t⟩
theorem c3164t_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164t.values = true := by
  decide +kernel
noncomputable def c3164 : VerifiedNonhalting4 := ⟨c3164M,
  GhostNGram.check_neverHalts c3164M c3164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3164t_closed)⟩
noncomputable def c3165M : Machine 4 := unpackMachine4 25345907497
noncomputable def c3165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3ff00c10f04ff000c0cf00fc0cfc
noncomputable def c3165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fc83f3f0ffcff
noncomputable def c3165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3165tl c3165tr
noncomputable def c3165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3165t⟩
theorem c3165tl_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165tl.values = true := by
  decide +kernel
theorem c3165tr_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165tr.values = true := by
  decide +kernel
theorem c3165t_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3165tl c3165tr (by decide +kernel) c3165tl_closed c3165tr_closed
noncomputable def c3165 : VerifiedNonhalting4 := ⟨c3165M,
  GhostNGram.check_neverHalts c3165M c3165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3165t_closed)⟩
noncomputable def c3166M : Machine 4 := unpackMachine4 25409907497
noncomputable def c3166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c10f04cfc00c0cf03fc0ffc
noncomputable def c3166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fc83f3f0ffcff
noncomputable def c3166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3166tl c3166tr
noncomputable def c3166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3166t⟩
theorem c3166tl_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tl.values = true := by
  decide +kernel
theorem c3166tr_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tr.values = true := by
  decide +kernel
theorem c3166t_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3166tl c3166tr (by decide +kernel) c3166tl_closed c3166tr_closed
noncomputable def c3166 : VerifiedNonhalting4 := ⟨c3166M,
  GhostNGram.check_neverHalts c3166M c3166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3166t_closed)⟩
noncomputable def c3167M : Machine 4 := unpackMachine4 25473907497
noncomputable def c3167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fc33203043fd33f003033c0ff03ff03f2
noncomputable def c3167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3167t⟩
theorem c3167t_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167t.values = true := by
  decide +kernel
noncomputable def c3167 : VerifiedNonhalting4 := ⟨c3167M,
  GhostNGram.check_neverHalts c3167M c3167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3167t_closed)⟩
noncomputable def c3168M : Machine 4 := unpackMachine4 5313907597
noncomputable def c3168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3f200c8332000c0fd3ff00c13fc003030c0cf033f03fd
noncomputable def c3168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3168t⟩
theorem c3168t_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168t.values = true := by
  decide +kernel
noncomputable def c3168 : VerifiedNonhalting4 := ⟨c3168M,
  GhostNGram.check_neverHalts c3168M c3168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3168t_closed)⟩
noncomputable def c3169M : Machine 4 := unpackMachine4 16670707597
noncomputable def c3169tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f433fc00304f0fdfc0f0f0fc000c3f0300c3c3f0fc
noncomputable def c3169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00e3cfcbf3f203fcbf0f2fc0c803323c3c833f2
noncomputable def c3169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3169tll c3169tlr
noncomputable def c3169trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33ffc0fc333f3ccfff3cefc33833ce3cf38f03f
noncomputable def c3169trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0cffcf3fffcffcf0ff0fcfcff3fffcfff0ff
noncomputable def c3169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3903) c3169trl c3169trr
noncomputable def c3169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c3169tl c3169tr
noncomputable def c3169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3169t⟩
theorem c3169tll_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tll.values = true := by
  decide +kernel
theorem c3169tlr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tlr.values = true := by
  decide +kernel
theorem c3169tl_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3169tll c3169tlr (by decide +kernel) c3169tll_closed c3169tlr_closed
theorem c3169trl_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169trl.values = true := by
  decide +kernel
theorem c3169trr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169trr.values = true := by
  decide +kernel
theorem c3169tr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3903) c3169trl c3169trr (by decide +kernel) c3169trl_closed c3169trr_closed
theorem c3169t_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c3169tl c3169tr (by decide +kernel) c3169tl_closed c3169tr_closed
noncomputable def c3169 : VerifiedNonhalting4 := ⟨c3169M,
  GhostNGram.check_neverHalts c3169M c3169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3169t_closed)⟩
noncomputable def c3170M : Machine 4 := unpackMachine4 18113907597
noncomputable def c3170tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccbc0fd00ff7c032fc3f033fc000c330300c3c000c1
noncomputable def c3170tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc33ff3cffff3fffc0fcf0fffcfc80ff2fc00ff0ff
noncomputable def c3170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c3170tl c3170tr
noncomputable def c3170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3170t⟩
theorem c3170tl_closed : every (GhostNGram.checkLocal c3170M c3170S 2) c3170tl.values = true := by
  decide +kernel
theorem c3170tr_closed : every (GhostNGram.checkLocal c3170M c3170S 2) c3170tr.values = true := by
  decide +kernel
theorem c3170t_closed : every (GhostNGram.checkLocal c3170M c3170S 2) c3170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c3170tl c3170tr (by decide +kernel) c3170tl_closed c3170tr_closed
noncomputable def c3170 : VerifiedNonhalting4 := ⟨c3170M,
  GhostNGram.check_neverHalts c3170M c3170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3170t_closed)⟩
noncomputable def c3171M : Machine 4 := unpackMachine4 18305907597
noncomputable def c3171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8ffc03043fd30f3c3c00c0cf03fc0cfc
noncomputable def c3171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff00cc3ff0fccff
noncomputable def c3171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3171tl c3171tr
noncomputable def c3171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3171t⟩
theorem c3171tl_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tl.values = true := by
  decide +kernel
theorem c3171tr_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tr.values = true := by
  decide +kernel
theorem c3171t_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3171tl c3171tr (by decide +kernel) c3171tl_closed c3171tr_closed
noncomputable def c3171 : VerifiedNonhalting4 := ⟨c3171M,
  GhostNGram.check_neverHalts c3171M c3171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3171t_closed)⟩
noncomputable def c3172M : Machine 4 := unpackMachine4 18945907597
noncomputable def c3172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4ffc0304cfc00c0cf03fc3cfc
noncomputable def c3172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fcbc33f0ffcff
noncomputable def c3172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3172tl c3172tr
noncomputable def c3172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3172t⟩
theorem c3172tl_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172tl.values = true := by
  decide +kernel
theorem c3172tr_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172tr.values = true := by
  decide +kernel
theorem c3172t_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3172tl c3172tr (by decide +kernel) c3172tl_closed c3172tr_closed
noncomputable def c3172 : VerifiedNonhalting4 := ⟨c3172M,
  GhostNGram.check_neverHalts c3172M c3172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3172t_closed)⟩
noncomputable def c3173M : Machine 4 := unpackMachine4 69115277
noncomputable def c3173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0ce0f383320ff403200380c103303cc3fc003030c0cf000300fd
noncomputable def c3173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3173t⟩
theorem c3173t_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173t.values = true := by
  decide +kernel
noncomputable def c3173 : VerifiedNonhalting4 := ⟨c3173M,
  GhostNGram.check_neverHalts c3173M c3173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3173t_closed)⟩
noncomputable def c3174M : Machine 4 := unpackMachine4 72315277
noncomputable def c3174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc103303cc0004ff000c0c3033c000c
noncomputable def c3174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303383ce030c33203f43fd00c800e
noncomputable def c3174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c3174tl c3174tr
noncomputable def c3174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3174t⟩
theorem c3174tl_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174tl.values = true := by
  decide +kernel
theorem c3174tr_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174tr.values = true := by
  decide +kernel
theorem c3174t_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c3174tl c3174tr (by decide +kernel) c3174tl_closed c3174tr_closed
noncomputable def c3174 : VerifiedNonhalting4 := ⟨c3174M,
  GhostNGram.check_neverHalts c3174M c3174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3174t_closed)⟩
noncomputable def c3175M : Machine 4 := unpackMachine4 75515277
noncomputable def c3175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303383ce0cc83fd00c800e03040cc0f30cf000c0c303fc00fd
noncomputable def c3175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3175t⟩
theorem c3175t_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175t.values = true := by
  decide +kernel
noncomputable def c3175 : VerifiedNonhalting4 := ⟨c3175M,
  GhostNGram.check_neverHalts c3175M c3175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3175t_closed)⟩
noncomputable def c3176M : Machine 4 := unpackMachine4 85115277
noncomputable def c3176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383c30c3833200380ce03040cc0f30cf000c03303fc03fd
noncomputable def c3176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3176t⟩
theorem c3176t_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176t.values = true := by
  decide +kernel
noncomputable def c3176 : VerifiedNonhalting4 := ⟨c3176M,
  GhostNGram.check_neverHalts c3176M c3176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3176t_closed)⟩
noncomputable def c3177M : Machine 4 := unpackMachine4 88315277
noncomputable def c3177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30103303cc0004cf000c0c303cc0ff0
noncomputable def c3177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30c380ce0f3833203f43fd00c800e
noncomputable def c3177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3177tl c3177tr
noncomputable def c3177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3177t⟩
theorem c3177tl_closed : every (GhostNGram.checkLocal c3177M c3177S 1) c3177tl.values = true := by
  decide +kernel
theorem c3177tr_closed : every (GhostNGram.checkLocal c3177M c3177S 1) c3177tr.values = true := by
  decide +kernel
theorem c3177t_closed : every (GhostNGram.checkLocal c3177M c3177S 1) c3177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3177tl c3177tr (by decide +kernel) c3177tl_closed c3177tr_closed
noncomputable def c3177 : VerifiedNonhalting4 := ⟨c3177M,
  GhostNGram.check_neverHalts c3177M c3177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3177t_closed)⟩
noncomputable def c3178M : Machine 4 := unpackMachine4 91515277
noncomputable def c3178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303383ce0cc83fd00c800e03040cc0f30cf000c0c303fc00fd
noncomputable def c3178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3178t⟩
theorem c3178t_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178t.values = true := by
  decide +kernel
noncomputable def c3178 : VerifiedNonhalting4 := ⟨c3178M,
  GhostNGram.check_neverHalts c3178M c3178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3178t_closed)⟩
noncomputable def c3179M : Machine 4 := unpackMachine4 94715277
noncomputable def c3179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040cc0f303f000c00f033c0ff0
noncomputable def c3179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0c0ce0ff433200383ce
noncomputable def c3179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3179tl c3179tr
noncomputable def c3179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3179t⟩
theorem c3179tl_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179tl.values = true := by
  decide +kernel
theorem c3179tr_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179tr.values = true := by
  decide +kernel
theorem c3179t_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3179tl c3179tr (by decide +kernel) c3179tl_closed c3179tr_closed
noncomputable def c3179 : VerifiedNonhalting4 := ⟨c3179M,
  GhostNGram.check_neverHalts c3179M c3179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3179t_closed)⟩
noncomputable def c3180M : Machine 4 := unpackMachine4 101115277
noncomputable def c3180tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cc0c03000ccc033030f0000c03030cc0c330f0
noncomputable def c3180tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff700fd303f700c1c0f30c3cc0030400fd
noncomputable def c3180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c3180tll c3180tlr
noncomputable def c3180trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f8003ec00fb033230ff4c03200cc8c332
noncomputable def c3180trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0f0fc333f0c33c300f0f03c330f0c0fc3
noncomputable def c3180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196862) c3180trl c3180trr
noncomputable def c3180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c3180tl c3180tr
noncomputable def c3180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c3180t⟩
theorem c3180tll_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180tll.values = true := by
  decide +kernel
theorem c3180tlr_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180tlr.values = true := by
  decide +kernel
theorem c3180tl_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c3180tll c3180tlr (by decide +kernel) c3180tll_closed c3180tlr_closed
theorem c3180trl_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180trl.values = true := by
  decide +kernel
theorem c3180trr_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180trr.values = true := by
  decide +kernel
theorem c3180tr_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196862) c3180trl c3180trr (by decide +kernel) c3180trl_closed c3180trr_closed
theorem c3180t_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c3180tl c3180tr (by decide +kernel) c3180tl_closed c3180tr_closed
noncomputable def c3180 : VerifiedNonhalting4 := ⟨c3180M,
  GhostNGram.check_neverHalts c3180M c3180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3180t_closed)⟩
noncomputable def c3181M : Machine 4 := unpackMachine4 117115277
noncomputable def c3181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303f83fe0cc83c10ff403e0f30ff00330cf000c00f00fc00c1
noncomputable def c3181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3181t⟩
theorem c3181t_closed : every (GhostNGram.checkLocal c3181M c3181S 1) c3181t.values = true := by
  decide +kernel
noncomputable def c3181 : VerifiedNonhalting4 := ⟨c3181M,
  GhostNGram.check_neverHalts c3181M c3181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3181t_closed)⟩
noncomputable def c3182M : Machine 4 := unpackMachine4 120315277
noncomputable def c3182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0f0c03e0ff433203f83cc0304ff000c0cf003303c1
noncomputable def c3182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3182t⟩
theorem c3182t_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182t.values = true := by
  decide +kernel
noncomputable def c3182 : VerifiedNonhalting4 := ⟨c3182M,
  GhostNGram.check_neverHalts c3182M c3182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3182t_closed)⟩
noncomputable def c3183M : Machine 4 := unpackMachine4 123515277
noncomputable def c3183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff4c032303f403cc00307c0fdf0330f00c3033030f0000c33030cc03030cc
noncomputable def c3183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c303f0c33c3300f800feccf0f30f200fcbc0f200cc8c0f20c3cb003e
noncomputable def c3183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c3183tl c3183tr
noncomputable def c3183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c3183t⟩
theorem c3183tl_closed : every (GhostNGram.checkLocal c3183M c3183S 2) c3183tl.values = true := by
  decide +kernel
theorem c3183tr_closed : every (GhostNGram.checkLocal c3183M c3183S 2) c3183tr.values = true := by
  decide +kernel
theorem c3183t_closed : every (GhostNGram.checkLocal c3183M c3183S 2) c3183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c3183tl c3183tr (by decide +kernel) c3183tl_closed c3183tr_closed
noncomputable def c3183 : VerifiedNonhalting4 := ⟨c3183M,
  GhostNGram.check_neverHalts c3183M c3183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3183t_closed)⟩
noncomputable def c3184M : Machine 4 := unpackMachine4 126715277
noncomputable def c3184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040cc0f30ff000c0c3033c000c
noncomputable def c3184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe030c03e0ff40320cc80fe
noncomputable def c3184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3184tl c3184tr
noncomputable def c3184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3184t⟩
theorem c3184tl_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184tl.values = true := by
  decide +kernel
theorem c3184tr_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184tr.values = true := by
  decide +kernel
theorem c3184t_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3184tl c3184tr (by decide +kernel) c3184tl_closed c3184tr_closed
noncomputable def c3184 : VerifiedNonhalting4 := ⟨c3184M,
  GhostNGram.check_neverHalts c3184M c3184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3184t_closed)⟩
noncomputable def c3185M : Machine 4 := unpackMachine4 14145915297
noncomputable def c3185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f40c1c3073cc33303cc3f300ccffc0c0cf3c003030c0cf03fc30cc
noncomputable def c3185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f3f0c03f03fc3c33ccb0030cc83fdcff4ffdcccb3c3
noncomputable def c3185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3185tl c3185tr
noncomputable def c3185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3185t⟩
theorem c3185tl_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185tl.values = true := by
  decide +kernel
theorem c3185tr_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185tr.values = true := by
  decide +kernel
theorem c3185t_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3185tl c3185tr (by decide +kernel) c3185tl_closed c3185tr_closed
noncomputable def c3185 : VerifiedNonhalting4 := ⟨c3185M,
  GhostNGram.check_neverHalts c3185M c3185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3185t_closed)⟩
noncomputable def c3186M : Machine 4 := unpackMachine4 15425915297
noncomputable def c3186t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00ff4033203f0c00c1000c030f000f30303d
noncomputable def c3186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c3186t⟩
theorem c3186t_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186t.values = true := by
  decide +kernel
noncomputable def c3186 : VerifiedNonhalting4 := ⟨c3186M,
  GhostNGram.check_neverHalts c3186M c3186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3186t_closed)⟩
noncomputable def c3187M : Machine 4 := unpackMachine4 5185915437
noncomputable def c3187tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0c3cf0f00fcf3c0ff000c3c3033c3ff0
noncomputable def c3187tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03070c133f4ffcf3f03fccff3ffc
noncomputable def c3187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3187tll c3187tlr
noncomputable def c3187trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33ccbf32000c332cff4ffdfff7332
noncomputable def c3187trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf3f0ffc3003f0cf
noncomputable def c3187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c3187trl c3187trr
noncomputable def c3187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3187tl c3187tr
noncomputable def c3187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3187t⟩
theorem c3187tll_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tll.values = true := by
  decide +kernel
theorem c3187tlr_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tlr.values = true := by
  decide +kernel
theorem c3187tl_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3187tll c3187tlr (by decide +kernel) c3187tll_closed c3187tlr_closed
theorem c3187trl_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187trl.values = true := by
  decide +kernel
theorem c3187trr_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187trr.values = true := by
  decide +kernel
theorem c3187tr_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c3187trl c3187trr (by decide +kernel) c3187trl_closed c3187trr_closed
theorem c3187t_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3187tl c3187tr (by decide +kernel) c3187tl_closed c3187tr_closed
noncomputable def c3187 : VerifiedNonhalting4 := ⟨c3187M,
  GhostNGram.check_neverHalts c3187M c3187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3187t_closed)⟩
noncomputable def c3188M : Machine 4 := unpackMachine4 7745915437
noncomputable def c3188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcfcf00fc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f0fffd0cc83cf0ff4cfdf3f7ffc0ff0ffc0304ffd
noncomputable def c3188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3188tl c3188tr
noncomputable def c3188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3188t⟩
theorem c3188tl_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tl.values = true := by
  decide +kernel
theorem c3188tr_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tr.values = true := by
  decide +kernel
theorem c3188t_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3188tl c3188tr (by decide +kernel) c3188tl_closed c3188tr_closed
noncomputable def c3188 : VerifiedNonhalting4 := ⟨c3188M,
  GhostNGram.check_neverHalts c3188M c3188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3188t_closed)⟩
noncomputable def c3189M : Machine 4 := unpackMachine4 9025915437
noncomputable def c3189tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c3189tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c3189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c3189tll c3189tlr
noncomputable def c3189trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffdfcf40fd030433d3cf4cfd
noncomputable def c3189trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0cc80c30f0cccf
noncomputable def c3189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3189trl c3189trr
noncomputable def c3189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c3189tl c3189tr
noncomputable def c3189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3189t⟩
theorem c3189tll_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tll.values = true := by
  decide +kernel
theorem c3189tlr_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tlr.values = true := by
  decide +kernel
theorem c3189tl_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c3189tll c3189tlr (by decide +kernel) c3189tll_closed c3189tlr_closed
theorem c3189trl_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189trl.values = true := by
  decide +kernel
theorem c3189trr_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189trr.values = true := by
  decide +kernel
theorem c3189tr_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3189trl c3189trr (by decide +kernel) c3189trl_closed c3189trr_closed
theorem c3189t_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c3189tl c3189tr (by decide +kernel) c3189tl_closed c3189tr_closed
noncomputable def c3189 : VerifiedNonhalting4 := ⟨c3189M,
  GhostNGram.check_neverHalts c3189M c3189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3189t_closed)⟩
noncomputable def c3190M : Machine 4 := unpackMachine4 11585915437
noncomputable def c3190tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3cf00fc0ff0fcc00f000c3c300cc0cf0
noncomputable def c3190tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff00fcf0f0f3cfcf0cfc
noncomputable def c3190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c3190tll c3190tlr
noncomputable def c3190trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fff4332000c3fd0f04cfdf3f4ffd
noncomputable def c3190trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3c3cf3f3c30f003cc0ff03cf0f
noncomputable def c3190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c3190trl c3190trr
noncomputable def c3190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3190tl c3190tr
noncomputable def c3190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3190t⟩
theorem c3190tll_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tll.values = true := by
  decide +kernel
theorem c3190tlr_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tlr.values = true := by
  decide +kernel
theorem c3190tl_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c3190tll c3190tlr (by decide +kernel) c3190tll_closed c3190tlr_closed
theorem c3190trl_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190trl.values = true := by
  decide +kernel
theorem c3190trr_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190trr.values = true := by
  decide +kernel
theorem c3190tr_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c3190trl c3190trr (by decide +kernel) c3190trl_closed c3190trr_closed
theorem c3190t_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3190tl c3190tr (by decide +kernel) c3190tl_closed c3190tr_closed
noncomputable def c3190 : VerifiedNonhalting4 := ⟨c3190M,
  GhostNGram.check_neverHalts c3190M c3190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3190t_closed)⟩
noncomputable def c3191M : Machine 4 := unpackMachine4 20545915437
noncomputable def c3191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3c3c03f0cfc0fc0ff000c3c3033c0c3c
noncomputable def c3191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3320f0c3ff33f7cfdfff00c10f043fd
noncomputable def c3191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3191tl c3191tr
noncomputable def c3191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3191t⟩
theorem c3191tl_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191tl.values = true := by
  decide +kernel
theorem c3191tr_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191tr.values = true := by
  decide +kernel
theorem c3191t_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3191tl c3191tr (by decide +kernel) c3191tl_closed c3191tr_closed
noncomputable def c3191 : VerifiedNonhalting4 := ⟨c3191M,
  GhostNGram.check_neverHalts c3191M c3191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3191t_closed)⟩
noncomputable def c3192M : Machine 4 := unpackMachine4 21825915437
noncomputable def c3192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f0cf000c3c303fc00fc
noncomputable def c3192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3320f0c3ff0ff4ffd0f04cfdf3f7ffd
noncomputable def c3192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3192tl c3192tr
noncomputable def c3192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3192t⟩
theorem c3192tl_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192tl.values = true := by
  decide +kernel
theorem c3192tr_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192tr.values = true := by
  decide +kernel
theorem c3192t_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3192tl c3192tr (by decide +kernel) c3192tl_closed c3192tr_closed
noncomputable def c3192 : VerifiedNonhalting4 := ⟨c3192M,
  GhostNGram.check_neverHalts c3192M c3192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3192t_closed)⟩
noncomputable def c3193M : Machine 4 := unpackMachine4 5185915457
noncomputable def c3193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0033ff43320f0ccfd0304c3d03f003033c0ff00ff03fd
noncomputable def c3193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3193t⟩
theorem c3193t_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193t.values = true := by
  decide +kernel
noncomputable def c3193 : VerifiedNonhalting4 := ⟨c3193M,
  GhostNGram.check_neverHalts c3193M c3193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3193t_closed)⟩
noncomputable def c3194M : Machine 4 := unpackMachine4 7745915457
noncomputable def c3194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3c3033cffd33f43fd0cc8c3d0ff00c13fc00300cc0cf003f0f3d
noncomputable def c3194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3194t⟩
theorem c3194t_closed : every (GhostNGram.checkLocal c3194M c3194S 1) c3194t.values = true := by
  decide +kernel
noncomputable def c3194 : VerifiedNonhalting4 := ⟨c3194M,
  GhostNGram.check_neverHalts c3194M c3194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3194t_closed)⟩
noncomputable def c3195M : Machine 4 := unpackMachine4 9025915457
noncomputable def c3195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f43fc0c040c133c0ff000c0c303cc00fc
noncomputable def c3195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0cc83c3033cffd03f4cfd0ff4032
noncomputable def c3195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3195tl c3195tr
noncomputable def c3195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3195t⟩
theorem c3195tl_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195tl.values = true := by
  decide +kernel
theorem c3195tr_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195tr.values = true := by
  decide +kernel
theorem c3195t_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3195tl c3195tr (by decide +kernel) c3195tl_closed c3195tr_closed
noncomputable def c3195 : VerifiedNonhalting4 := ⟨c3195M,
  GhostNGram.check_neverHalts c3195M c3195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3195t_closed)⟩
noncomputable def c3196M : Machine 4 := unpackMachine4 10305915457
noncomputable def c3196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0cc83fd3ff43c330f43fc0304ff000c0cf003f0cfd
noncomputable def c3196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3196t⟩
theorem c3196t_closed : every (GhostNGram.checkLocal c3196M c3196S 1) c3196t.values = true := by
  decide +kernel
noncomputable def c3196 : VerifiedNonhalting4 := ⟨c3196M,
  GhostNGram.check_neverHalts c3196M c3196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3196t_closed)⟩
noncomputable def c3197M : Machine 4 := unpackMachine4 11585915457
noncomputable def c3197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103f03fc03043f000c00f033c0ff0
noncomputable def c3197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c33233f43fd3ff4303
noncomputable def c3197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3197tl c3197tr
noncomputable def c3197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3197t⟩
theorem c3197tl_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197tl.values = true := by
  decide +kernel
theorem c3197tr_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197tr.values = true := by
  decide +kernel
theorem c3197t_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3197tl c3197tr (by decide +kernel) c3197tl_closed c3197tr_closed
noncomputable def c3197 : VerifiedNonhalting4 := ⟨c3197M,
  GhostNGram.check_neverHalts c3197M c3197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3197t_closed)⟩
noncomputable def c3198M : Machine 4 := unpackMachine4 15425915457
noncomputable def c3198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0cc83fd3ff43c330f43fc0304ff000c0cf003f0cfd
noncomputable def c3198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3198t⟩
theorem c3198t_closed : every (GhostNGram.checkLocal c3198M c3198S 1) c3198t.values = true := by
  decide +kernel
noncomputable def c3198 : VerifiedNonhalting4 := ⟨c3198M,
  GhostNGram.check_neverHalts c3198M c3198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3198t_closed)⟩
noncomputable def c3199M : Machine 4 := unpackMachine4 20545915457
noncomputable def c3199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fcffd33f43fd0cc83c10ff00c13fc003033c03f003f0c3d
noncomputable def c3199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3199t⟩
theorem c3199t_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199t.values = true := by
  decide +kernel
noncomputable def c3199 : VerifiedNonhalting4 := ⟨c3199M,
  GhostNGram.check_neverHalts c3199M c3199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3199t_closed)⟩
noncomputable def c3200M : Machine 4 := unpackMachine4 21825915457
noncomputable def c3200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff3ff4cfd0ff43320f043fc0304ff000c0cf003f0c3d
noncomputable def c3200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3200t⟩
theorem c3200t_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200t.values = true := by
  decide +kernel
noncomputable def c3200 : VerifiedNonhalting4 := ⟨c3200M,
  GhostNGram.check_neverHalts c3200M c3200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3200t_closed)⟩
noncomputable def c3201M : Machine 4 := unpackMachine4 24385915457
noncomputable def c3201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0cc83fd3ff43c330f43fc0304ff000c0cf003f0cfd
noncomputable def c3201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3201t⟩
theorem c3201t_closed : every (GhostNGram.checkLocal c3201M c3201S 1) c3201t.values = true := by
  decide +kernel
noncomputable def c3201 : VerifiedNonhalting4 := ⟨c3201M,
  GhostNGram.check_neverHalts c3201M c3201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3201t_closed)⟩
noncomputable def c3202M : Machine 4 := unpackMachine4 75515477
noncomputable def c3202tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc003f300fc303f030f0000c03030cc0c330f0
noncomputable def c3202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd303f403fdc0ff400fd30ff000c1c030700fd
noncomputable def c3202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197628) c3202tll c3202tlr
noncomputable def c3202trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ce0c03b300e0c338c332300c80332c0cc8c00e
noncomputable def c3202trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3c3f0ccfc30ff0f33c3c0f0cc3c30cf0c0fc3
noncomputable def c3202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c3202trl c3202trr
noncomputable def c3202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c3202tl c3202tr
noncomputable def c3202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c3202t⟩
theorem c3202tll_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202tll.values = true := by
  decide +kernel
theorem c3202tlr_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202tlr.values = true := by
  decide +kernel
theorem c3202tl_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197628) c3202tll c3202tlr (by decide +kernel) c3202tll_closed c3202tlr_closed
theorem c3202trl_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202trl.values = true := by
  decide +kernel
theorem c3202trr_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202trr.values = true := by
  decide +kernel
theorem c3202tr_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c3202trl c3202trr (by decide +kernel) c3202trl_closed c3202trr_closed
theorem c3202t_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c3202tl c3202tr (by decide +kernel) c3202tl_closed c3202tr_closed
noncomputable def c3202 : VerifiedNonhalting4 := ⟨c3202M,
  GhostNGram.check_neverHalts c3202M c3202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3202t_closed)⟩
noncomputable def c3203M : Machine 4 := unpackMachine4 91515477
noncomputable def c3203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03f03fc0304cf000c0c303cc0ff0
noncomputable def c3203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c38cce3f38c0e00c8332003830e
noncomputable def c3203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3203tl c3203tr
noncomputable def c3203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3203t⟩
theorem c3203tl_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203tl.values = true := by
  decide +kernel
theorem c3203tr_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203tr.values = true := by
  decide +kernel
theorem c3203t_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3203tl c3203tr (by decide +kernel) c3203tl_closed c3203tr_closed
noncomputable def c3203 : VerifiedNonhalting4 := ⟨c3203M,
  GhostNGram.check_neverHalts c3203M c3203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3203t_closed)⟩
noncomputable def c3204M : Machine 4 := unpackMachine4 117115477
noncomputable def c3204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83c30cc8c3e33f83fc0304ff000c0cf003f03fd
noncomputable def c3204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3204t⟩
theorem c3204t_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204t.values = true := by
  decide +kernel
noncomputable def c3204 : VerifiedNonhalting4 := ⟨c3204M,
  GhostNGram.check_neverHalts c3204M c3204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3204t_closed)⟩
noncomputable def c3205M : Machine 4 := unpackMachine4 120315477
noncomputable def c3205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0cc3e0ff433233f83fc0304ff000c0cf003f00fd
noncomputable def c3205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3205t⟩
theorem c3205t_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205t.values = true := by
  decide +kernel
noncomputable def c3205 : VerifiedNonhalting4 := ⟨c3205M,
  GhostNGram.check_neverHalts c3205M c3205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3205t_closed)⟩
noncomputable def c3206M : Machine 4 := unpackMachine4 123515477
noncomputable def c3206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8ffc03043fd03f0cfc00c0cf03fc03fc
noncomputable def c3206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c3206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3206tl c3206tr
noncomputable def c3206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3206t⟩
theorem c3206tl_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206tl.values = true := by
  decide +kernel
theorem c3206tr_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206tr.values = true := by
  decide +kernel
theorem c3206t_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3206tl c3206tr (by decide +kernel) c3206tl_closed c3206tr_closed
noncomputable def c3206 : VerifiedNonhalting4 := ⟨c3206M,
  GhostNGram.check_neverHalts c3206M c3206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3206t_closed)⟩
noncomputable def c3207M : Machine 4 := unpackMachine4 5185915497
noncomputable def c3207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x332cff4ffdc3073fc03043fdc3f3ff003f3cf000c0cf03fc03fc
noncomputable def c3207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cc0f033cccf003f3c33f0f0033cc80030f0f00f
noncomputable def c3207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3207tl c3207tr
noncomputable def c3207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3207t⟩
theorem c3207tl_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207tl.values = true := by
  decide +kernel
theorem c3207tr_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207tr.values = true := by
  decide +kernel
theorem c3207t_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3207tl c3207tr (by decide +kernel) c3207tl_closed c3207tr_closed
noncomputable def c3207 : VerifiedNonhalting4 := ⟨c3207M,
  GhostNGram.check_neverHalts c3207M c3207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3207t_closed)⟩
noncomputable def c3208M : Machine 4 := unpackMachine4 11585915497
noncomputable def c3208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43fc0304ff000c033033c00fc
noncomputable def c3208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cc0f000c3c3003c30f
noncomputable def c3208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3208tl c3208tr
noncomputable def c3208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3208t⟩
theorem c3208tl_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tl.values = true := by
  decide +kernel
theorem c3208tr_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tr.values = true := by
  decide +kernel
theorem c3208t_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3208tl c3208tr (by decide +kernel) c3208tl_closed c3208tr_closed
noncomputable def c3208 : VerifiedNonhalting4 := ⟨c3208M,
  GhostNGram.check_neverHalts c3208M c3208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3208t_closed)⟩
noncomputable def c3209M : Machine 4 := unpackMachine4 15425915497
noncomputable def c3209t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff00ff4033203f0c00c1000c030f000ff0f03d
noncomputable def c3209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c3209t⟩
theorem c3209t_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209t.values = true := by
  decide +kernel
noncomputable def c3209 : VerifiedNonhalting4 := ⟨c3209M,
  GhostNGram.check_neverHalts c3209M c3209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3209t_closed)⟩
noncomputable def c3210M : Machine 4 := unpackMachine4 20545915497
noncomputable def c3210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0cc83c330fc3fc0304ff000c0cf003f03fd
noncomputable def c3210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3210t⟩
theorem c3210t_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210t.values = true := by
  decide +kernel
noncomputable def c3210 : VerifiedNonhalting4 := ⟨c3210M,
  GhostNGram.check_neverHalts c3210M c3210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3210t_closed)⟩
noncomputable def c3211M : Machine 4 := unpackMachine4 21825915497
noncomputable def c3211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c30ff433230fc3fc0304ff000c0cf003f00fd
noncomputable def c3211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3211t⟩
theorem c3211t_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211t.values = true := by
  decide +kernel
noncomputable def c3211 : VerifiedNonhalting4 := ⟨c3211M,
  GhostNGram.check_neverHalts c3211M c3211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3211t_closed)⟩
noncomputable def c3212M : Machine 4 := unpackMachine4 24385915497
noncomputable def c3212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3c330fccff0ff43fc0304ff000c0cf003f0332
noncomputable def c3212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3212t⟩
theorem c3212t_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212t.values = true := by
  decide +kernel
noncomputable def c3212 : VerifiedNonhalting4 := ⟨c3212M,
  GhostNGram.check_neverHalts c3212M c3212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3212t_closed)⟩
noncomputable def c3213M : Machine 4 := unpackMachine4 197115277
noncomputable def c3213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0ce0f383320ff403200380c103303cc3fc003030c0cf000300fd
noncomputable def c3213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3213t⟩
theorem c3213t_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213t.values = true := by
  decide +kernel
noncomputable def c3213 : VerifiedNonhalting4 := ⟨c3213M,
  GhostNGram.check_neverHalts c3213M c3213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3213t_closed)⟩
noncomputable def c3214M : Machine 4 := unpackMachine4 203515217
noncomputable def c3214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0f0c00e00c833203380c103f4cf000c0c303fc03fd
noncomputable def c3214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3214t⟩
theorem c3214t_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214t.values = true := by
  decide +kernel
noncomputable def c3214 : VerifiedNonhalting4 := ⟨c3214M,
  GhostNGram.check_neverHalts c3214M c3214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3214t_closed)⟩
noncomputable def c3215M : Machine 4 := unpackMachine4 2766715217
noncomputable def c3215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc803d03f43fd3fc000100c0c3033c00c1
noncomputable def c3215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f0c00f033c00300380ce0f380c3
noncomputable def c3215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3215tl c3215tr
noncomputable def c3215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3215t⟩
theorem c3215tl_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tl.values = true := by
  decide +kernel
theorem c3215tr_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tr.values = true := by
  decide +kernel
theorem c3215t_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3215tl c3215tr (by decide +kernel) c3215tl_closed c3215tr_closed
noncomputable def c3215 : VerifiedNonhalting4 := ⟨c3215M,
  GhostNGram.check_neverHalts c3215M c3215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3215t_closed)⟩
noncomputable def c3216M : Machine 4 := unpackMachine4 4046715217
noncomputable def c3216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fd0ff4ff000c0c3033c00c1
noncomputable def c3216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c00300380ce0f383c3
noncomputable def c3216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3216tl c3216tr
noncomputable def c3216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3216t⟩
theorem c3216tl_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216tl.values = true := by
  decide +kernel
theorem c3216tr_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216tr.values = true := by
  decide +kernel
theorem c3216t_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3216tl c3216tr (by decide +kernel) c3216tl_closed c3216tr_closed
noncomputable def c3216 : VerifiedNonhalting4 := ⟨c3216M,
  GhostNGram.check_neverHalts c3216M c3216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3216t_closed)⟩
noncomputable def c3217M : Machine 4 := unpackMachine4 5326715217
noncomputable def c3217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c00303383ce0f0c03203f43fd3fc003030c0cf00304332
noncomputable def c3217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3217t⟩
theorem c3217t_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217t.values = true := by
  decide +kernel
noncomputable def c3217 : VerifiedNonhalting4 := ⟨c3217M,
  GhostNGram.check_neverHalts c3217M c3217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3217t_closed)⟩
noncomputable def c3218M : Machine 4 := unpackMachine4 7886715217
noncomputable def c3218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf003c3ce0f0c30f0cc80c10ff4cf000c03303fc00ce
noncomputable def c3218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3218t⟩
theorem c3218t_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218t.values = true := by
  decide +kernel
noncomputable def c3218 : VerifiedNonhalting4 := ⟨c3218M,
  GhostNGram.check_neverHalts c3218M c3218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3218t_closed)⟩
noncomputable def c3219M : Machine 4 := unpackMachine4 9166715217
noncomputable def c3219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00043010304cf000c0c303cc0ff0
noncomputable def c3219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c3ce00c833203383c3
noncomputable def c3219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3219tl c3219tr
noncomputable def c3219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3219t⟩
theorem c3219tl_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219tl.values = true := by
  decide +kernel
theorem c3219tr_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219tr.values = true := by
  decide +kernel
theorem c3219t_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3219tl c3219tr (by decide +kernel) c3219tl_closed c3219tr_closed
noncomputable def c3219 : VerifiedNonhalting4 := ⟨c3219M,
  GhostNGram.check_neverHalts c3219M c3219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3219t_closed)⟩
noncomputable def c3220M : Machine 4 := unpackMachine4 10446715217
noncomputable def c3220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0f3833203383c30ff40c103f4cf000c0c303fc0032
noncomputable def c3220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3220t⟩
theorem c3220t_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220t.values = true := by
  decide +kernel
noncomputable def c3220 : VerifiedNonhalting4 := ⟨c3220M,
  GhostNGram.check_neverHalts c3220M c3220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3220t_closed)⟩
noncomputable def c3221M : Machine 4 := unpackMachine4 15566715217
noncomputable def c3221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4c3d03f4cfd3fc0c0100c0c3033c00c1
noncomputable def c3221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c300fc0ff03383ce00c83320038003
noncomputable def c3221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3221tl c3221tr
noncomputable def c3221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3221t⟩
theorem c3221tl_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221tl.values = true := by
  decide +kernel
theorem c3221tr_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221tr.values = true := by
  decide +kernel
theorem c3221t_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3221tl c3221tr (by decide +kernel) c3221tl_closed c3221tr_closed
noncomputable def c3221 : VerifiedNonhalting4 := ⟨c3221M,
  GhostNGram.check_neverHalts c3221M c3221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3221t_closed)⟩
noncomputable def c3222M : Machine 4 := unpackMachine4 16846715217
noncomputable def c3222tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13fc3ff00304cf000c0c30f0c3cf0
noncomputable def c3222tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc803230cb3fdc3f4cfd0ff4ffd
noncomputable def c3222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3222tll c3222tlr
noncomputable def c3222trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030f3b3ce3f3b0ce3cc8c0e0338cce
noncomputable def c3222trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fcf0cfc300fc0ff
noncomputable def c3222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c3222trl c3222trr
noncomputable def c3222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3222tl c3222tr
noncomputable def c3222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3222t⟩
theorem c3222tll_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tll.values = true := by
  decide +kernel
theorem c3222tlr_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tlr.values = true := by
  decide +kernel
theorem c3222tl_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3222tll c3222tlr (by decide +kernel) c3222tll_closed c3222tlr_closed
theorem c3222trl_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222trl.values = true := by
  decide +kernel
theorem c3222trr_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222trr.values = true := by
  decide +kernel
theorem c3222tr_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c3222trl c3222trr (by decide +kernel) c3222trl_closed c3222trr_closed
theorem c3222t_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3222tl c3222tr (by decide +kernel) c3222tl_closed c3222tr_closed
noncomputable def c3222 : VerifiedNonhalting4 := ⟨c3222M,
  GhostNGram.check_neverHalts c3222M c3222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3222t_closed)⟩
noncomputable def c3223M : Machine 4 := unpackMachine4 18126715217
noncomputable def c3223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc00c1c307cf000c0c3033c0ff0
noncomputable def c3223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323ccbffd0ff73fd3ff7032
noncomputable def c3223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3223tll c3223tlr
noncomputable def c3223trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0cc03c3383cecf3bc03
noncomputable def c3223trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff30ffc3f03ffcff
noncomputable def c3223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c3223trl c3223trr
noncomputable def c3223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3223tl c3223tr
noncomputable def c3223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3223t⟩
theorem c3223tll_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tll.values = true := by
  decide +kernel
theorem c3223tlr_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tlr.values = true := by
  decide +kernel
theorem c3223tl_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3223tll c3223tlr (by decide +kernel) c3223tll_closed c3223tlr_closed
theorem c3223trl_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223trl.values = true := by
  decide +kernel
theorem c3223trr_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223trr.values = true := by
  decide +kernel
theorem c3223tr_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c3223trl c3223trr (by decide +kernel) c3223trl_closed c3223trr_closed
theorem c3223t_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3223tl c3223tr (by decide +kernel) c3223tl_closed c3223tr_closed
noncomputable def c3223 : VerifiedNonhalting4 := ⟨c3223M,
  GhostNGram.check_neverHalts c3223M c3223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3223t_closed)⟩
noncomputable def c3224M : Machine 4 := unpackMachine4 20686715217
noncomputable def c3224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3833203383c30f04ff00304cf000c00f00fc03fd
noncomputable def c3224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3224t⟩
theorem c3224t_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224t.values = true := by
  decide +kernel
noncomputable def c3224 : VerifiedNonhalting4 := ⟨c3224M,
  GhostNGram.check_neverHalts c3224M c3224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3224t_closed)⟩
noncomputable def c3225M : Machine 4 := unpackMachine4 21966715217
noncomputable def c3225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3c303383ce00fc3c10ff4ff000c0cf00304332
noncomputable def c3225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3225t⟩
theorem c3225t_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225t.values = true := by
  decide +kernel
noncomputable def c3225 : VerifiedNonhalting4 := ⟨c3225M,
  GhostNGram.check_neverHalts c3225M c3225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3225t_closed)⟩
noncomputable def c3226M : Machine 4 := unpackMachine4 24526715217
noncomputable def c3226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203f43fd00c8ff000c0c3033c00c1
noncomputable def c3226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc0c303383ce000c3c3
noncomputable def c3226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3226tl c3226tr
noncomputable def c3226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3226t⟩
theorem c3226tl_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226tl.values = true := by
  decide +kernel
theorem c3226tr_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226tr.values = true := by
  decide +kernel
theorem c3226t_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3226tl c3226tr (by decide +kernel) c3226tl_closed c3226tr_closed
noncomputable def c3226 : VerifiedNonhalting4 := ⟨c3226M,
  GhostNGram.check_neverHalts c3226M c3226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3226t_closed)⟩
noncomputable def c3227M : Machine 4 := unpackMachine4 222715277
noncomputable def c3227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x332303c8c0fd00ff4c032cc03030cc000c330300c3c000c1
noncomputable def c3227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c303f0f330303c0c33c30c00f300330038c0ce00f383303
noncomputable def c3227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c3227tl c3227tr
noncomputable def c3227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c3227t⟩
theorem c3227tl_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227tl.values = true := by
  decide +kernel
theorem c3227tr_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227tr.values = true := by
  decide +kernel
theorem c3227t_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c3227tl c3227tr (by decide +kernel) c3227tl_closed c3227tr_closed
noncomputable def c3227 : VerifiedNonhalting4 := ⟨c3227M,
  GhostNGram.check_neverHalts c3227M c3227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3227t_closed)⟩
noncomputable def c3228M : Machine 4 := unpackMachine4 229115277
noncomputable def c3228t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c33c3ccf0cc0fe00cc8c03e00ff803fd00304c0fdcc0300030cc0c030f00c330c032
noncomputable def c3228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c3228t⟩
theorem c3228t_closed : every (GhostNGram.checkLocal c3228M c3228S 2) c3228t.values = true := by
  decide +kernel
noncomputable def c3228 : VerifiedNonhalting4 := ⟨c3228M,
  GhostNGram.check_neverHalts c3228M c3228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3228t_closed)⟩
noncomputable def c3229M : Machine 4 := unpackMachine4 5352315217
noncomputable def c3229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30f40fd33f4ff000c0c3033c00c1
noncomputable def c3229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f0c00f033c3fe00c833203f8003
noncomputable def c3229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3229tl c3229tr
noncomputable def c3229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3229t⟩
theorem c3229tl_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229tl.values = true := by
  decide +kernel
theorem c3229tr_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229tr.values = true := by
  decide +kernel
theorem c3229t_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3229tl c3229tr (by decide +kernel) c3229tl_closed c3229tr_closed
noncomputable def c3229 : VerifiedNonhalting4 := ⟨c3229M,
  GhostNGram.check_neverHalts c3229M c3229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3229t_closed)⟩
noncomputable def c3230M : Machine 4 := unpackMachine4 18152315217
noncomputable def c3230tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c304c3df3c0ff000c0c3033c3ff0
noncomputable def c3230tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c0c8332ccc8ffd33f43fdcff7ffd
noncomputable def c3230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3230tll c3230tlr
noncomputable def c3230trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0f3fe03fb0fe0ffbc03
noncomputable def c3230trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c3230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3230trl c3230trr
noncomputable def c3230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3230tl c3230tr
noncomputable def c3230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3230t⟩
theorem c3230tll_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tll.values = true := by
  decide +kernel
theorem c3230tlr_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tlr.values = true := by
  decide +kernel
theorem c3230tl_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3230tll c3230tlr (by decide +kernel) c3230tll_closed c3230tlr_closed
theorem c3230trl_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230trl.values = true := by
  decide +kernel
theorem c3230trr_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230trr.values = true := by
  decide +kernel
theorem c3230tr_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3230trl c3230trr (by decide +kernel) c3230trl_closed c3230trr_closed
theorem c3230t_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3230tl c3230tr (by decide +kernel) c3230tl_closed c3230tr_closed
noncomputable def c3230 : VerifiedNonhalting4 := ⟨c3230M,
  GhostNGram.check_neverHalts c3230M c3230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3230t_closed)⟩
noncomputable def c3231M : Machine 4 := unpackMachine4 2795515217
noncomputable def c3231tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc00c1c307cf000c3c3033c0ff0
noncomputable def c3231tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332fff7c320ccb3fd33f7cfd0ff4ffd
noncomputable def c3231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3231tll c3231tlr
noncomputable def c3231trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe33fbcfe0ff80fefcc8c3ef0fb0fe
noncomputable def c3231trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cfc3fff83c3cf0ffc3
noncomputable def c3231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3231trl c3231trr
noncomputable def c3231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3231tl c3231tr
noncomputable def c3231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3231t⟩
theorem c3231tll_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tll.values = true := by
  decide +kernel
theorem c3231tlr_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tlr.values = true := by
  decide +kernel
theorem c3231tl_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3231tll c3231tlr (by decide +kernel) c3231tll_closed c3231tlr_closed
theorem c3231trl_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231trl.values = true := by
  decide +kernel
theorem c3231trr_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231trr.values = true := by
  decide +kernel
theorem c3231tr_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3231trl c3231trr (by decide +kernel) c3231trl_closed c3231trr_closed
theorem c3231t_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3231tl c3231tr (by decide +kernel) c3231tl_closed c3231tr_closed
noncomputable def c3231 : VerifiedNonhalting4 := ⟨c3231M,
  GhostNGram.check_neverHalts c3231M c3231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3231t_closed)⟩
noncomputable def c3232M : Machine 4 := unpackMachine4 4075515217
noncomputable def c3232tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc00c1c307cf000c3c3033c0ff0
noncomputable def c3232tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbffd0ff73fd3ff7c32
noncomputable def c3232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3232tll c3232tlr
noncomputable def c3232trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffef3f83fecffb0fe30fbc3e03f8cfe
noncomputable def c3232trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3ffc30f0f3c33f0c3cf
noncomputable def c3232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3232trl c3232trr
noncomputable def c3232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3232tl c3232tr
noncomputable def c3232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3232t⟩
theorem c3232tll_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tll.values = true := by
  decide +kernel
theorem c3232tlr_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tlr.values = true := by
  decide +kernel
theorem c3232tl_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3232tll c3232tlr (by decide +kernel) c3232tll_closed c3232tlr_closed
theorem c3232trl_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232trl.values = true := by
  decide +kernel
theorem c3232trr_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232trr.values = true := by
  decide +kernel
theorem c3232tr_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3232trl c3232trr (by decide +kernel) c3232trl_closed c3232trr_closed
theorem c3232t_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3232tl c3232tr (by decide +kernel) c3232tl_closed c3232tr_closed
noncomputable def c3232 : VerifiedNonhalting4 := ⟨c3232M,
  GhostNGram.check_neverHalts c3232M c3232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3232t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
