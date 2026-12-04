import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c2230M : Machine 4 := unpackMachine4 1285116677
noncomputable def c2230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f103f30fc03c4c3c00c3030f0c3c3c
noncomputable def c2230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fc32f3c4cfdf3f4c0e
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2230t⟩
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tl.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tr.values = true := by
  decide +kernel
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 1301116677
noncomputable def c2231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f103f30fc03c703c00c3c3000f0c3c
noncomputable def c2231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0ef3f4c32f0c83cf
noncomputable def c2231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2231tl c2231tr
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2231t⟩
theorem c2231tl_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tl.values = true := by
  decide +kernel
theorem c2231tr_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tr.values = true := by
  decide +kernel
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2231tl c2231tr (by decide +kernel) c2231tl_closed c2231tr_closed
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 1310716677
noncomputable def c2232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c40fc00c3c3030f30fc
noncomputable def c2232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f00ff0c8c0e003c3cf
noncomputable def c2232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2232tl c2232tr
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2232t⟩
theorem c2232tl_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tl.values = true := by
  decide +kernel
theorem c2232tr_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tr.values = true := by
  decide +kernel
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2232tl c2232tr (by decide +kernel) c2232tl_closed c2232tr_closed
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 1317116677
noncomputable def c2233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcf30fbcfdf0c83cfc3c70fc03c4c3c00c3c3003f0cfd
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2233t⟩
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  decide +kernel
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 1320316677
noncomputable def c2234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3cc3ef3f7c320f3f0f1f0c40f103f0030f0c0c3cc3f0cfd
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2234t⟩
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  decide +kernel
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 1323516677
noncomputable def c2235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcf30fbcfdf0c83cfc3c70fc03c4c3c00c3c3003f0cfd
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2235t⟩
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  decide +kernel
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 1333116677
noncomputable def c2236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcf30fbcfdf0c83cfc3c70fc03c4c3c00c3c3003f0cfd
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2236t⟩
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  decide +kernel
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 1339516677
noncomputable def c2237tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f00fc00c3c3030f30fc
noncomputable def c2237tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbcfdf0cb0f13ff3ffc03c4cfd
noncomputable def c2237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2237tll c2237tlr
noncomputable def c2237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fffecff8ffe0f3fcfec3f8cfef0f8ff2ffc8c3e03f83fe
noncomputable def c2237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2237tl c2237tr
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2237t⟩
theorem c2237tll_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tll.values = true := by
  decide +kernel
theorem c2237tlr_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tlr.values = true := by
  decide +kernel
theorem c2237tl_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2237tll c2237tlr (by decide +kernel) c2237tll_closed c2237tlr_closed
theorem c2237tr_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tr.values = true := by
  decide +kernel
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2237tl c2237tr (by decide +kernel) c2237tl_closed c2237tr_closed
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 1342716677
noncomputable def c2238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3f00f1c3c4c3c00c3c3000f00fc
noncomputable def c2238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30cbc3230fb0cf
noncomputable def c2238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2238tl c2238tr
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2238t⟩
theorem c2238tl_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tl.values = true := by
  decide +kernel
theorem c2238tr_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tr.values = true := by
  decide +kernel
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2238tl c2238tr (by decide +kernel) c2238tl_closed c2238tr_closed
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 2817916677
noncomputable def c2239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdf0cb0fd00f40fd33f403103c7c3000c0c3030f30f1
noncomputable def c2239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3ffc3003f3c3c30c3c33f0c0cf
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2239t⟩
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tl.values = true := by
  decide +kernel
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tr.values = true := by
  decide +kernel
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 3457916677
noncomputable def c2240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdf0cb0fdc0f40fd33f703103c7c3000c0c3030f30f1
noncomputable def c2240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3fff3f03f3f3f3cc3f33fccccf
noncomputable def c2240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2240tl c2240tr
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2240t⟩
theorem c2240tl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tl.values = true := by
  decide +kernel
theorem c2240tr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tr.values = true := by
  decide +kernel
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2240tl c2240tr (by decide +kernel) c2240tl_closed c2240tr_closed
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 3845116677
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cef0c80ce0f3fcfdc3c4cfd30f0030f0c003c03c4c32
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 3877116677
noncomputable def c2242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3c0fec3fb3cff3f70f133f4c3c00c3c3003c7c32
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2242t⟩
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  decide +kernel
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 3880316677
noncomputable def c2243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc3c4c3d33f4c3100c3c3030f00f1
noncomputable def c2243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf00f80fec3fb0cf
noncomputable def c2243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2243tl c2243tr
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2243t⟩
theorem c2243tl_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tl.values = true := by
  decide +kernel
theorem c2243tr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tr.values = true := by
  decide +kernel
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2243tl c2243tr (by decide +kernel) c2243tl_closed c2243tr_closed
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 3883516677
noncomputable def c2244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc3f8c3e03f83cff3f70f133f4c3c00c3c3003c7c32
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2244t⟩
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  decide +kernel
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 3896316677
noncomputable def c2245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c43f13fc4cfc00c3c3030f3cfc
noncomputable def c2245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3c0fef3f7c32f0fb0fe
noncomputable def c2245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2245tl c2245tr
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2245t⟩
theorem c2245tl_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tl.values = true := by
  decide +kernel
theorem c2245tr_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tr.values = true := by
  decide +kernel
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2245tl c2245tr (by decide +kernel) c2245tl_closed c2245tr_closed
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 3899516677
noncomputable def c2246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f23fcbcfd03c4cfdf0cbcfc3ff0c3c00c3c3033f3ffc
noncomputable def c2246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf3ffbffe0f3fcfe0ffb0fef0f80fe33fb3fe
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2246t⟩
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tl.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tr.values = true := by
  decide +kernel
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 5185916677
noncomputable def c2247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cf003c0cf0f3fc3233f7cfd03c4030f0c0c3cc3c4003
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2247t⟩
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  decide +kernel
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 5249916677
noncomputable def c2248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f7c3203f70fd33f403103c7c3000c0c3030f30f1
noncomputable def c2248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cfff0c00f0f0f3c33f0c0cf
noncomputable def c2248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c2248tl c2248tr
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2248t⟩
theorem c2248tl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tl.values = true := by
  decide +kernel
theorem c2248tr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tr.values = true := by
  decide +kernel
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c2248tl c2248tr (by decide +kernel) c2248tl_closed c2248tr_closed
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 5505916677
noncomputable def c2249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f133c7cf130f3c3c00c3030f0c00f1
noncomputable def c2249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cff0c8003003f0cf
noncomputable def c2249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2249tl c2249tr
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2249t⟩
theorem c2249tl_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tl.values = true := by
  decide +kernel
theorem c2249tr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tr.values = true := by
  decide +kernel
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2249tl c2249tr (by decide +kernel) c2249tl_closed c2249tr_closed
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 5633916677
noncomputable def c2250tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcd6f5be801735bd6fa192c82f5be800320bd6fa005c82f5be884b20bd6fa1d2c8000ba0000e0bd6e80002800058c00000000600ab3800018064b20002e80003d6f5ba0
noncomputable def c2250tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5ea8382932400232c81095eb7ae5000b7adeb964c95eb7ae501560000e0a4c90017ae52ba4005eb940558003a9d84b35bd6fa0000000328100017adea740005eb7ae5
noncomputable def c2250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1730023480296) c2250tll c2250tlr
noncomputable def c2250trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x212602f5d4b015c0bd752c002807572f2ba4000183c00056f581764980bd752d92600004037498000100c002debacba93257aeb2c81095ebacb200017aeb30800056f5403
noncomputable def c2250trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24c956f565f04255bd597e4c902f565f00217ade55e4c9000065f04240bd597e126001795764997ade55c057000395784995bd752c00856f5d4b6498005e55e1265eb7957
noncomputable def c2250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1728278650187) c2250trl c2250trr
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749740264626) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f5b8017adea0bd40018000), (unpackWindows 10 3 5 0x10915d293240040057424c649802ac0028000), c2250t⟩
theorem c2250tll_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tll.values = true := by
  decide +kernel
theorem c2250tlr_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tlr.values = true := by
  decide +kernel
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1730023480296) c2250tll c2250tlr (by decide +kernel) c2250tll_closed c2250tlr_closed
theorem c2250trl_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250trl.values = true := by
  decide +kernel
theorem c2250trr_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250trr.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1728278650187) c2250trl c2250trr (by decide +kernel) c2250trl_closed c2250trr_closed
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749740264626) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 5889916677
noncomputable def c2251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f4c3100c3c3030f00f1
noncomputable def c2251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c2251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2251tl c2251tr
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2251t⟩
theorem c2251tl_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tl.values = true := by
  decide +kernel
theorem c2251tr_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tr.values = true := by
  decide +kernel
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2251tl c2251tr (by decide +kernel) c2251tl_closed c2251tr_closed
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 5953916677
noncomputable def c2252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f40f100c3c3030f30f1
noncomputable def c2252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c2252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2252tl c2252tr
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2252t⟩
theorem c2252tl_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tl.values = true := by
  decide +kernel
theorem c2252tr_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tr.values = true := by
  decide +kernel
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2252tl c2252tr (by decide +kernel) c2252tl_closed c2252tr_closed
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 6209916677
noncomputable def c2253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cf003c0cf0f3fc3233f7cfd03c4030f0c0c3cc3c4033
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2253t⟩
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  decide +kernel
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 6273916677
noncomputable def c2254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf233f7cfdf0c80f100c3c3030f30f1
noncomputable def c2254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2254t⟩
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tl.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tr.values = true := by
  decide +kernel
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 7685116677
noncomputable def c2255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f000f13fcf3ff3c3c3f3f03c03cf3f030000c3c0300c0f03f3c
noncomputable def c2255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cffcfcbf00e0cf3ff0320cfcbf0fdfc3c4f0fd3c0c8f3f2
noncomputable def c2255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2255tl c2255tr
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2255t⟩
theorem c2255tl_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tl.values = true := by
  decide +kernel
theorem c2255tr_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tr.values = true := by
  decide +kernel
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2255tl c2255tr (by decide +kernel) c2255tl_closed c2255tr_closed
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 7701116677
noncomputable def c2256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdfff00f1fcf033c3cf3cfc30f3cf0ffc033000c3c30fcc3c3c
noncomputable def c2256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcff33bc0efc3bfce3fc8cf2f3cbc323ff7ffdfccbff2
noncomputable def c2256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2256tl c2256tr
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2256t⟩
theorem c2256tl_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tl.values = true := by
  decide +kernel
theorem c2256tr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tr.values = true := by
  decide +kernel
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2256tl c2256tr (by decide +kernel) c2256tl_closed c2256tr_closed
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 7704316677
noncomputable def c2257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffc0c3cf0f3f3000c3c300cc3cf0
noncomputable def c2257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f4f3dfcf40f1fcf3cfcfff0c3d
noncomputable def c2257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2257tll c2257tlr
noncomputable def c2257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ef3c8ff2ffcbf323ff7ffdf0c8cf2
noncomputable def c2257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccff33bfce033fccf
noncomputable def c2257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2257trl c2257trr
noncomputable def c2257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2257tl c2257tr
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2257t⟩
theorem c2257tll_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tll.values = true := by
  decide +kernel
theorem c2257tlr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tlr.values = true := by
  decide +kernel
theorem c2257tl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2257tll c2257tlr (by decide +kernel) c2257tll_closed c2257tlr_closed
theorem c2257trl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257trl.values = true := by
  decide +kernel
theorem c2257trr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257trr.values = true := by
  decide +kernel
theorem c2257tr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2257trl c2257trr (by decide +kernel) c2257trl_closed c2257trr_closed
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2257tl c2257tr (by decide +kernel) c2257tl_closed c2257tr_closed
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 7710716677
noncomputable def c2258tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cffc003c30f3f3000c3c300cc3cf0
noncomputable def c2258tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff7ffc3cf3f3cf3f00f1
noncomputable def c2258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2258tll c2258tlr
noncomputable def c2258trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e3fcbff2f038cf2f0c8f32fccbcf2
noncomputable def c2258trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cf0fff38c0ff03ff0f
noncomputable def c2258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2258trl c2258trr
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2258t⟩
theorem c2258tll_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tll.values = true := by
  decide +kernel
theorem c2258tlr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tlr.values = true := by
  decide +kernel
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2258tll c2258tlr (by decide +kernel) c2258tll_closed c2258tlr_closed
theorem c2258trl_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258trl.values = true := by
  decide +kernel
theorem c2258trr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258trr.values = true := by
  decide +kernel
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2258trl c2258trr (by decide +kernel) c2258trl_closed c2258trr_closed
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 7717116677
noncomputable def c2259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdfff00f1fcf033c3cf3cfc30f3cf0ffc033000c3c30fcc3c3c
noncomputable def c2259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcff3fbc3efcfbffe3fc8cf2f3cbc323ff7ffdfccbff2
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2259t⟩
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tl.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tr.values = true := by
  decide +kernel
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 7720316677
noncomputable def c2260tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffc0c3cf0f3f3000c3c300cc3cf0
noncomputable def c2260tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c7cf1ffc7c31fcf3cfcfff3f31
noncomputable def c2260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2260tll c2260tlr
noncomputable def c2260trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3cbffd33f7cfd3ff7c32
noncomputable def c2260trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fffef0fbf3ef3f8ccf
noncomputable def c2260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2260trl c2260trr
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2260t⟩
theorem c2260tll_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tll.values = true := by
  decide +kernel
theorem c2260tlr_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tlr.values = true := by
  decide +kernel
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2260tll c2260tlr (by decide +kernel) c2260tll_closed c2260tlr_closed
theorem c2260trl_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260trl.values = true := by
  decide +kernel
theorem c2260trr_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260trr.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2260trl c2260trr (by decide +kernel) c2260trl_closed c2260trr_closed
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 7723516677
noncomputable def c2261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdfff00f1fcf033c3cf3cfc30f3cf0ffc033000c3c30fcc3c3c
noncomputable def c2261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcff3fbc3efcfbffe3fc8cf2f3cbc323ff7ffdfccbff2
noncomputable def c2261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2261tl c2261tr
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2261t⟩
theorem c2261tl_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tl.values = true := by
  decide +kernel
theorem c2261tr_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tr.values = true := by
  decide +kernel
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2261tl c2261tr (by decide +kernel) c2261tl_closed c2261tr_closed
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 7733116677
noncomputable def c2262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4ffcfff0cfc3cf3f3cf3f3c3cffc0c3cfcc0030f0c0330f3c033c
noncomputable def c2262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3fcfef0fbf3efff8ff233cbcf2f0cbcfd3ff7ffdfccbff2
noncomputable def c2262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2262tl c2262tr
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2262t⟩
theorem c2262tl_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tl.values = true := by
  decide +kernel
theorem c2262tr_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tr.values = true := by
  decide +kernel
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2262tl c2262tr (by decide +kernel) c2262tl_closed c2262tr_closed
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 7736316677
noncomputable def c2263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdfff00f1fcf033c3cf3cfc30f3cf0ffc033000c3c30fcc3c3c
noncomputable def c2263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcff3fbc3efcfbffe3fc8cf2f3cbc323ff7ffdfccbff2
noncomputable def c2263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2263tl c2263tr
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2263t⟩
theorem c2263tl_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tl.values = true := by
  decide +kernel
theorem c2263tr_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tr.values = true := by
  decide +kernel
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2263tl c2263tr (by decide +kernel) c2263tl_closed c2263tr_closed
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 7739516677
noncomputable def c2264tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffc0c3cf0f3f3000c3c300cc3cf0
noncomputable def c2264tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f133f4ffcfcf0cfcf3f3ffc
noncomputable def c2264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2264tll c2264tlr
noncomputable def c2264trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0fc8ff2ffc8cf2fff7c32fccbcf2
noncomputable def c2264trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffe33fbcfe0ffbffe
noncomputable def c2264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2264trl c2264trr
noncomputable def c2264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2264tl c2264tr
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2264t⟩
theorem c2264tll_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tll.values = true := by
  decide +kernel
theorem c2264tlr_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tlr.values = true := by
  decide +kernel
theorem c2264tl_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2264tll c2264tlr (by decide +kernel) c2264tll_closed c2264tlr_closed
theorem c2264trl_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264trl.values = true := by
  decide +kernel
theorem c2264trr_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264trr.values = true := by
  decide +kernel
theorem c2264tr_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2264trl c2264trr (by decide +kernel) c2264trl_closed c2264trr_closed
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2264tl c2264tr (by decide +kernel) c2264tl_closed c2264tr_closed
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 7742716677
noncomputable def c2265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f40f133f7cfc3cf3f3cfff3c3cffc0c3cfcc0030f0c0330f3c033c
noncomputable def c2265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccff3fbffef33fc3e3fcbff233cbffdf0cbf32f3cbf3e
noncomputable def c2265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2265tl c2265tr
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2265t⟩
theorem c2265tl_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tl.values = true := by
  decide +kernel
theorem c2265tr_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tr.values = true := by
  decide +kernel
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2265tl c2265tr (by decide +kernel) c2265tl_closed c2265tr_closed
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 9473916677
noncomputable def c2266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3d0ffc0303c003c43cf0000c3f0300c3c033f0
noncomputable def c2266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c0cc303f0c033200ff40ffd3c0c80f32
noncomputable def c2266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2266tl c2266tr
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2266t⟩
theorem c2266tl_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266tl.values = true := by
  decide +kernel
theorem c2266tr_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266tr.values = true := by
  decide +kernel
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2266tl c2266tr (by decide +kernel) c2266tl_closed c2266tr_closed
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 10245116677
noncomputable def c2267tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x646f1ba8726b1bc6ea00060071ba8726a01c6ea269a8071ba8000a0001231c97000048c00000000600a938000180724e0000602697000048c
noncomputable def c2267tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe379b1000178de6c400000032810152000e2752e4800389d725d1bc537269746f14dc725c01c537269700714dc002601c5370009c6f14dc
noncomputable def c2267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652887784360) c2267tll c2267tlr
noncomputable def c2267trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x134de2aaba4b92000dd192e48e2aaba04d238aaae92e4de2aaba01520000e092e4800038204d238de3552e4de378d504d378de3540000e2a616
noncomputable def c2267trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x269746f152700271bc549dc9700715279a5c01c549dc9746f152704d378ddd180005e2a64e4b9238ddd181348e377464b9378ddd180028071527
noncomputable def c2267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82812352326) c2267trl c2267trr
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298302990549) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f1b8e378de201c40018000), (unpackWindows 8 3 5 0x2734b9c9702694b9202a40028000), c2267t⟩
theorem c2267tll_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tll.values = true := by
  decide +kernel
theorem c2267tlr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tlr.values = true := by
  decide +kernel
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652887784360) c2267tll c2267tlr (by decide +kernel) c2267tll_closed c2267tlr_closed
theorem c2267trl_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267trl.values = true := by
  decide +kernel
theorem c2267trr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267trr.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82812352326) c2267trl c2267trr (by decide +kernel) c2267trl_closed c2267trr_closed
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298302990549) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 10261116677
noncomputable def c2268tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cfcfc3fff00c0f3fc30000c3f030030c3ff30
noncomputable def c2268tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf3fcc80f0e0cf3cf0323c3f4fcfd3fff4fc32
noncomputable def c2268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2268tl c2268tr
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2268t⟩
theorem c2268tl_closed : every (GhostNGram.checkLocal c2268M c2268S 2) c2268tl.values = true := by
  decide +kernel
theorem c2268tr_closed : every (GhostNGram.checkLocal c2268M c2268S 2) c2268tr.values = true := by
  decide +kernel
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 2) c2268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2268tl c2268tr (by decide +kernel) c2268tl_closed c2268tr_closed
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 10280316677
noncomputable def c2269tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc400f10cfc4f3f13c3f3f0fc000c3f0300c0f3f031
noncomputable def c2269tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3fff3e0cf3cf3cf03cf83f3efc3f4f032fc0f8ff3e
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2269t⟩
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269tl.values = true := by
  decide +kernel
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269tr.values = true := by
  decide +kernel
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 10283516677
noncomputable def c2270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c8f0fdfc3f4f0323c3f3f0fc000c3f0300c0f000f1
noncomputable def c2270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3fff3e0cf3cf3cf03cf83f3e3cfcbf3f2fc0f8ff3e
noncomputable def c2270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2270tl c2270tr
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2270t⟩
theorem c2270tl_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270tl.values = true := by
  decide +kernel
theorem c2270tr_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270tr.values = true := by
  decide +kernel
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2270tl c2270tr (by decide +kernel) c2270tl_closed c2270tr_closed
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 10293116677
noncomputable def c2271t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcf833cf3c0f8f0fd3c0c80f3e003c430fc0f3f00cf0000c3f0300c0f003f1
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2271t⟩
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271t.values = true := by
  decide +kernel
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 10299516677
noncomputable def c2272tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fc0fff03cfcff3f033fc0fcf030fc000c3f0300c0f3f0fc
noncomputable def c2272tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f8f3f203fc8fff23c0c80cf2003c4f0fdfc3f403f2
noncomputable def c2272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2272tll c2272tlr
noncomputable def c2272trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcfeff3fbf0fe033f83cfeffcf830fe03cf83f3e3fcf8f0fe
noncomputable def c2272trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3ffffe0cf3cf3cf03ff83ffe0cff8f3fefcff8fffe
noncomputable def c2272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2272trl c2272trr
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c2272t⟩
theorem c2272tll_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272tll.values = true := by
  decide +kernel
theorem c2272tlr_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272tlr.values = true := by
  decide +kernel
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2272tll c2272tlr (by decide +kernel) c2272tll_closed c2272tlr_closed
theorem c2272trl_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272trl.values = true := by
  decide +kernel
theorem c2272trr_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272trr.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2272trl c2272trr (by decide +kernel) c2272trl_closed c2272trr_closed
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 11649916677
noncomputable def c2273t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf03f0c0f0f3c0c803fd03ff40c03003c4303c03cc433f0000c3f0300ffc0f0fd
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c2273t⟩
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273t.values = true := by
  decide +kernel
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 11905916677
noncomputable def c2274tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1fffc0303c0f0f3ff30000c3f030ff0c3f3f0
noncomputable def c2274tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0300c0f0f0cf3cfc323f3f4fffd3c0c8ff32
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2274t⟩
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tl.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tr.values = true := by
  decide +kernel
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 12033916677
noncomputable def c2275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c400fd0c0f03ff0fffc03c3c0cfc3fc30ffcc3f030000c030300f0c3f3f0
noncomputable def c2275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf03f0c0c0300f0c0f0f03cc8f0323f0c8fffd3f3f40ffd000c8ff32
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2275t⟩
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275tl.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275tr.values = true := by
  decide +kernel
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 12609916677
noncomputable def c2276tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1fffc0303c0f0f3ff30000c3f030ff0c3f3f0
noncomputable def c2276tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf030cc0f0f0cf3cfc323f3f4fffd3c0c8ff32
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2276t⟩
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276tl.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276tr.values = true := by
  decide +kernel
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 12673916677
noncomputable def c2277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f4303c0f0f000f1ffcc3f3f0000c3f030ff0c3fff0
noncomputable def c2277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf030cc0f0f0cf3cff323fff4f0323f0c800f2
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2277t⟩
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tl.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tr.values = true := by
  decide +kernel
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 14085116677
noncomputable def c2278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f0c3c00c3030f0c3c3c
noncomputable def c2278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc32f3c4cfdf3f7c0e
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2278t⟩
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  decide +kernel
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 14101116677
noncomputable def c2279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff03bcfdf0c83ff03c4cfcf3f0c3c00c3c30f0f0cfd
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2279t⟩
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  decide +kernel
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 14104316677
noncomputable def c2280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f00f130f7c3c00c3c3030f0cfc
noncomputable def c2280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff3f7c32f038cff
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2280t⟩
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tl.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tr.values = true := by
  decide +kernel
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 14110716677
noncomputable def c2281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30ffc32f03bc3f33f7cfc03c4c3c00c3c3033f3cfd
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2281t⟩
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  decide +kernel
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 14117116677
noncomputable def c2282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ef3f7c320fffcfc03c4c3c00c3c3033f0cfd
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2282t⟩
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  decide +kernel
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 14120316677
noncomputable def c2283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fbcfdf0c83ff03c7cfcf0c4c3c00c3c3033f0cfd
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2283t⟩
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  decide +kernel
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 14123516677
noncomputable def c2284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ef3f7c320fffcfc03c4c3c00c3c3033f0cfd
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2284t⟩
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  decide +kernel
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 14133116677
noncomputable def c2285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ef3f7c320fffcfc03c4c3c00c3c3033f0cfd
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2285t⟩
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  decide +kernel
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 14136316677
noncomputable def c2286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ef3f7c320fffcfc03c4c3c00c3c3033f0cfd
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2286t⟩
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  decide +kernel
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 14139516677
noncomputable def c2287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7ffc03c4cfd33f3cfc00c3c3030f0ffc
noncomputable def c2287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fe0fcbc3e33f8ffe
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2287t⟩
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tl.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tr.values = true := by
  decide +kernel
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 14142716677
noncomputable def c2288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cbc3ef3fccfdf3f00f1f0f0030f0c0c3c33f3cfd
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2288t⟩
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  decide +kernel
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 15361916677
noncomputable def c2289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc320ffcfff03c4cfd00c3c3030f3cfd
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2289t⟩
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  decide +kernel
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 16645116677
noncomputable def c2290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffccef0c8cce0fffcfdc3c4cfd30f0030f0c303c03c4c32
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2290t⟩
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  decide +kernel
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 16654716677
noncomputable def c2291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fff03f333bcce0ffcc3233f7cfd03c4030f0c0c3cc3c7c32
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2291t⟩
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  decide +kernel
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 16661116677
noncomputable def c2292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3cf3f3c03c7c3c00c3c3030f033c
noncomputable def c2292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcccef0c8cf2f3cbcce
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2292t⟩
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tl.values = true := by
  decide +kernel
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tr.values = true := by
  decide +kernel
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 16670716677
noncomputable def c2293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfdf0cbc3c00c3c3030f00f1
noncomputable def c2293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcf3f333bcce0cfff3f
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2293t⟩
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tl.values = true := by
  decide +kernel
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tr.values = true := by
  decide +kernel
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 16677116677
noncomputable def c2294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfef0c8cfe0ffc0f133f4c3c00c3c30f0f3cfd
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2294t⟩
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  decide +kernel
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 16680316677
noncomputable def c2295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c3030f00f1
noncomputable def c2295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2295t⟩
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tl.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tr.values = true := by
  decide +kernel
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 16683516677
noncomputable def c2296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfef0f8cfe0ffccfdf3f4c3c00c3c3003c7c32
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2296t⟩
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  decide +kernel
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 16686716677
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3f33fbcfe0ffccfdf3f4c3c00c3c3003c7c32
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 16693116677
noncomputable def c2298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fbcfdf0cbcfe03c4ffcfff0c3c00c3c300ff0cfd
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2298t⟩
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  decide +kernel
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 16699516677
noncomputable def c2299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c4cfdf3f4cfc00c3c3030f0ffc
noncomputable def c2299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fef0f8cfef3f8ffe
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2299t⟩
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tl.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tr.values = true := by
  decide +kernel
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 16702716677
noncomputable def c2300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0ffccfdf3f4c3c00c3c3003c7c32
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2300t⟩
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  decide +kernel
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 17985916677
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c4cf1f3c4c3c00c3030f0c3c3c
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cbc03f0ffcff
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 18049916677
noncomputable def c2302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f7c3203f70fd33f703103c7c3000c0c3030f30f1
noncomputable def c2302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffff0fc3f0f0f3c33f0ccff
noncomputable def c2302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c2302tl c2302tr
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2302t⟩
theorem c2302tl_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tl.values = true := by
  decide +kernel
theorem c2302tr_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tr.values = true := by
  decide +kernel
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c2302tl c2302tr (by decide +kernel) c2302tl_closed c2302tr_closed
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 18305916677
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc03f0ffcfff3f40f133f4c3c00c3c30f0f3c32
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 18625916677
noncomputable def c2304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0c8cfdf3f4c3c00c3c3003c7c33
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2304t⟩
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  decide +kernel
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 18689916677
noncomputable def c2305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff3f40f133f4c3c00c3c30f0c7c32
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2305t⟩
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  decide +kernel
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 18753916677
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0c8cfdf3f4c3c00c3c3003c7c33
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 19009916677
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0c8cfdf3f4c3c00c3c3003c7c33
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 20485116677
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf13fff3fffc0fff0cffcf3ff33ffcf03f0f03c303f3f030000c0c0300c0f00ffc
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff0cffcf3cefcf3b33ff0cf3bf032cc03bf0fdcc3c4f0fd3c0cb33ce
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 20501116677
noncomputable def c2309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1fff00f10ff0cfcf3f0ffc3cf3c3c0cf03f000c3c3030f3f3c
noncomputable def c2309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffffff3bcce3f383fff038ff2ffc8cf2f3f7c32f3c8cce
noncomputable def c2309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2309tl c2309tr
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2309t⟩
theorem c2309tl_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tl.values = true := by
  decide +kernel
theorem c2309tr_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tr.values = true := by
  decide +kernel
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2309tl c2309tr (by decide +kernel) c2309tl_closed c2309tr_closed
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 20510716677
noncomputable def c2310tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3ff030f3c3c03c3cf000c3c30fcc03f0
noncomputable def c2310tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff43f133f7cfd3ff3ffc33f3cfc0ff00f1
noncomputable def c2310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2310tll c2310tlr
noncomputable def c2310trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf338f0efc38cceffc8c0ef0cbf32f3cbc0e
noncomputable def c2310trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f0ffcffff0fc33fff3803f30fcf3f
noncomputable def c2310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2310trl c2310trr
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2310t⟩
theorem c2310tll_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tll.values = true := by
  decide +kernel
theorem c2310tlr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tlr.values = true := by
  decide +kernel
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2310tll c2310tlr (by decide +kernel) c2310tll_closed c2310tlr_closed
theorem c2310trl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310trl.values = true := by
  decide +kernel
theorem c2310trr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310trr.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2310trl c2310trr (by decide +kernel) c2310trl_closed c2310trr_closed
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 20517116677
noncomputable def c2311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffc30f3c3c00c3c300fc0cfc
noncomputable def c2311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0f8cfe33f7cfdf0cbcfe
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2311t⟩
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tl.values = true := by
  decide +kernel
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tr.values = true := by
  decide +kernel
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 20520316677
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f40f1fff3c310fc4cfc0ff03f000c3c3030f0ffc
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffcfe3ffbc3efff7c3233fbffe
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 20523516677
noncomputable def c2313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f130f0cfc00c3c300fc03fc
noncomputable def c2313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33fbcfef3f7c32f0f8ffe
noncomputable def c2313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2313tl c2313tr
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2313t⟩
theorem c2313tl_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313tl.values = true := by
  decide +kernel
theorem c2313tr_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313tr.values = true := by
  decide +kernel
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2313tl c2313tr (by decide +kernel) c2313tl_closed c2313tr_closed
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 20533116677
noncomputable def c2314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffc30f0cfc00c3c300fc3cfc
noncomputable def c2314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33fbcfef3f7c32f0f8ffe
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2314t⟩
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tl.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tr.values = true := by
  decide +kernel
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 20539516677
noncomputable def c2315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f130f0cfc00c3c300fc03fc
noncomputable def c2315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfef0c83f2f0f83fe
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2315t⟩
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tl.values = true := by
  decide +kernel
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tr.values = true := by
  decide +kernel
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 20542716677
noncomputable def c2316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f130f0cfc00c3c300fc03fc
noncomputable def c2316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff3f8ffef0cbc3e33fbffe
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2316t⟩
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tl.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tr.values = true := by
  decide +kernel
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 21889916677
noncomputable def c2317t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc0ffd3c0c80fc3003c4f0fd000c3f0300c0f003fd
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2317t⟩
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317t.values = true := by
  decide +kernel
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 22209916677
noncomputable def c2318t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c33ff3c3f40ffd3c0c8303c03cc433f0000c3f0300ffc000f1
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2318t⟩
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318t.values = true := by
  decide +kernel
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 22273916677
noncomputable def c2319t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c33ff03ff4f03203cc8303c003c433f0000c3f0300ffc0f0fd
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2319t⟩
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319t.values = true := by
  decide +kernel
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 22337916677
noncomputable def c2320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fd3f3f4303c0f0f000f1ffcc3f3f0000c3f030ff0c3fff0
noncomputable def c2320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc0f0303f0c33ff3fcc800033fff4f0323f0c80c03
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2320t⟩
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tl.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tr.values = true := by
  decide +kernel
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 22657916677
noncomputable def c2321t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcf03203fcc33ff003c4f0fd000c3f0300c0f00ffd
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2321t⟩
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321t.values = true := by
  decide +kernel
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 22977916677
noncomputable def c2322t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff03ff4f03203fcc00f1000c3f0300c0f0f0fd
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2322t⟩
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322t.values = true := by
  decide +kernel
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 23045116677
noncomputable def c2323tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcf0f00fcc3f303c00c3030f0c0c3c
noncomputable def c2323tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c4cf1f3c7ffc0ff33fc3ff00f1
noncomputable def c2323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2323tll c2323tlr
noncomputable def c2323trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcceffc8c0ef03b3f230cbc320fc8ff2
noncomputable def c2323trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3ffffce0f3b3ce3f383ff
noncomputable def c2323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2323trl c2323trr
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2323t⟩
theorem c2323tll_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tll.values = true := by
  decide +kernel
theorem c2323tlr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tlr.values = true := by
  decide +kernel
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2323tll c2323tlr (by decide +kernel) c2323tll_closed c2323tlr_closed
theorem c2323trl_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323trl.values = true := by
  decide +kernel
theorem c2323trr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323trr.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2323trl c2323trr (by decide +kernel) c2323trl_closed c2323trr_closed
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 23054716677
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff23c3cbf0f23c0c8f0fdfc3f7f032fcff033fc3cff0303c000c3f030fc0f000f1
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ff0cffcf3ff30fffc03f00fffc3ff3ff380fce0ff38f0ce3ffcbfff2fc33bffce
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 23061116677
noncomputable def c2325tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffc0c3cf0f3f3000c3c300cc3cf0
noncomputable def c2325tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f133f4ffcfcf0cfcf3f3ffc
noncomputable def c2325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2325tll c2325tlr
noncomputable def c2325trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc83f23fc8cf2fff7c32fccbcf2
noncomputable def c2325trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcfcefc3bcce0f3bfce
noncomputable def c2325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2325trl c2325trr
noncomputable def c2325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2325tl c2325tr
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2325t⟩
theorem c2325tll_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tll.values = true := by
  decide +kernel
theorem c2325tlr_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tlr.values = true := by
  decide +kernel
theorem c2325tl_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2325tll c2325tlr (by decide +kernel) c2325tll_closed c2325tlr_closed
theorem c2325trl_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325trl.values = true := by
  decide +kernel
theorem c2325trr_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325trr.values = true := by
  decide +kernel
theorem c2325tr_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2325trl c2325trr (by decide +kernel) c2325trl_closed c2325trr_closed
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2325tl c2325tr (by decide +kernel) c2325tl_closed c2325tr_closed
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 23077116677
noncomputable def c2326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c2326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fef0c83f2f0f8ffe
noncomputable def c2326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2326tl c2326tr
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2326t⟩
theorem c2326tl_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tl.values = true := by
  decide +kernel
theorem c2326tr_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tr.values = true := by
  decide +kernel
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2326tl c2326tr (by decide +kernel) c2326tl_closed c2326tr_closed
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 23080316677
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf0f4cfdf3f4ffcf0c4c3c00c3c3033f00f1
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0ff8ffe0fcbc3ef3fbffe
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 23083516677
noncomputable def c2328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c4cfdf3f4cfc00c3c3030f0ffc
noncomputable def c2328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fef0f8cfef3f8ffe
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2328t⟩
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tl.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tr.values = true := by
  decide +kernel
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 23086716677
noncomputable def c2329t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcf03203ff800f1000c3f0300c0f0f0fd
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2329t⟩
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329t.values = true := by
  decide +kernel
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 23093116677
noncomputable def c2330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfd3ff3ffc03c4cfcf3f03f000c3c3030f03fc
noncomputable def c2330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfef0c83f2f0f83fe
noncomputable def c2330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2330tl c2330tr
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2330t⟩
theorem c2330tl_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tl.values = true := by
  decide +kernel
theorem c2330tr_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tr.values = true := by
  decide +kernel
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2330tl c2330tr (by decide +kernel) c2330tl_closed c2330tr_closed
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 23096316677
noncomputable def c2331tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fd003c40ff13c3f433fc000c3f0300c0f03ffc
noncomputable def c2331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffcfffe0cffcf3fe3c0c80ff23c3f80ffe
noncomputable def c2331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c2331tl c2331tr
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2331t⟩
theorem c2331tl_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331tl.values = true := by
  decide +kernel
theorem c2331tr_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331tr.values = true := by
  decide +kernel
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c2331tl c2331tr (by decide +kernel) c2331tl_closed c2331tr_closed
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 23099516677
noncomputable def c2332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c4cfdf3f4cfc00c3c3030f0ffc
noncomputable def c2332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fef0f8cfef3f8ffe
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2332t⟩
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tl.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tr.values = true := by
  decide +kernel
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 24833916677
noncomputable def c2333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff0cc83fdf0c83c333f4c3c03c4cf000c3c303fc3cfd
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2333t⟩
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  decide +kernel
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 446748677
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3c30c7c310cf333c00c3c3030f0f3c
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fcf2c0f8cc3c0cbc32f034ccdf334cf2
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 510748677
noncomputable def c2335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc370f1303430d30c7c3100c3c3030f00f1
noncomputable def c2335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30f0f2c0f8cc3c0cbc32fc34ccdf3340f2
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2335t⟩
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tl.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tr.values = true := by
  decide +kernel
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 20485156677
noncomputable def c2336tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303c30f33f03fc3ff033c3cf000c3030f0c03f0
noncomputable def c2336tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7c3103c70f1cff0ffcc3f0cfcf3f3ffc
noncomputable def c2336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2336tll c2336tlr
noncomputable def c2336trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cb3cd3f37fcd3337ccdcfc4ff1ffc43cd
noncomputable def c2336trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3f3bfcef038ccef33b03f
noncomputable def c2336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2336trl c2336trr
noncomputable def c2336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2336tl c2336tr
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2336t⟩
theorem c2336tll_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tll.values = true := by
  decide +kernel
theorem c2336tlr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tlr.values = true := by
  decide +kernel
theorem c2336tl_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2336tll c2336tlr (by decide +kernel) c2336tll_closed c2336tlr_closed
theorem c2336trl_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336trl.values = true := by
  decide +kernel
theorem c2336trr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336trr.values = true := by
  decide +kernel
theorem c2336tr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2336trl c2336trr (by decide +kernel) c2336trl_closed c2336trr_closed
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2336tl c2336tr (by decide +kernel) c2336tl_closed c2336tr_closed
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 20491556677
noncomputable def c2337tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f0ff0ffc0c3cf3c03f000c3c3033c33f0
noncomputable def c2337tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33373f13fc7ff103c70f1fff0c31f0c43f1
noncomputable def c2337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2337tll c2337tlr
noncomputable def c2337trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bc32003b00eff340320f373cd3f37032
noncomputable def c2337trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffcf3bfcec33bcce0f3b03f
noncomputable def c2337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2337trl c2337trr
noncomputable def c2337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2337tl c2337tr
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2337t⟩
theorem c2337tll_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tll.values = true := by
  decide +kernel
theorem c2337tlr_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tlr.values = true := by
  decide +kernel
theorem c2337tl_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2337tll c2337tlr (by decide +kernel) c2337tll_closed c2337tlr_closed
theorem c2337trl_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337trl.values = true := by
  decide +kernel
theorem c2337trr_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337trr.values = true := by
  decide +kernel
theorem c2337tr_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2337trl c2337trr (by decide +kernel) c2337trl_closed c2337trr_closed
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2337tl c2337tr (by decide +kernel) c2337tl_closed c2337tr_closed
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 20494756677
noncomputable def c2338tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff03cfc3f3f003fc3f0f0000c3f0303c3c033f0
noncomputable def c2338tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cd003c40ff13c3343ffcfffc0303c0cff3f031
noncomputable def c2338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2338tll c2338tlr
noncomputable def c2338trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cefff34f0323c3383fcd3cf37f3cd03f34ffcd
noncomputable def c2338trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffff0ffc0fff33ffc03fff00fcc0fff03fcc3ff
noncomputable def c2338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c2338trl c2338trr
noncomputable def c2338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2338tl c2338tr
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2338t⟩
theorem c2338tll_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338tll.values = true := by
  decide +kernel
theorem c2338tlr_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338tlr.values = true := by
  decide +kernel
theorem c2338tl_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2338tll c2338tlr (by decide +kernel) c2338tll_closed c2338tlr_closed
theorem c2338trl_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338trl.values = true := by
  decide +kernel
theorem c2338trr_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338trr.values = true := by
  decide +kernel
theorem c2338tr_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c2338trl c2338trr (by decide +kernel) c2338trl_closed c2338trr_closed
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2338tl c2338tr (by decide +kernel) c2338tl_closed c2338tr_closed
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
