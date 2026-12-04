import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c2244M : Machine 4 := unpackMachine4 1141573387
noncomputable def c2244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc3330f8f3e0cccc3233f4ffd00c400003303cc03c4f32
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2244t⟩
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  decide +kernel
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 1090373427
noncomputable def c2245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c0003c0030f00fc
noncomputable def c2245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfd30cbc3dfff003130f4cfd
noncomputable def c2245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2245tl c2245tr
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2245t⟩
theorem c2245tl_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tl.values = true := by
  decide +kernel
theorem c2245tr_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tr.values = true := by
  decide +kernel
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2245tl c2245tr (by decide +kernel) c2245tl_closed c2245tr_closed
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 1090373447
noncomputable def c2246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30cbc3300c40000ff0cfd
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2246t⟩
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  decide +kernel
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 1093573467
noncomputable def c2247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccfd30c8ccecff0031000303c0ff3031
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2247t⟩
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  decide +kernel
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 1125573467
noncomputable def c2248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cfc32f3f4c3233fbffc00c43fc0003c3c3ff0cfd
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2248t⟩
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  decide +kernel
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 1128773467
noncomputable def c2249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7ffc00c43fc0000cfcf3f0ffc
noncomputable def c2249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc3233f7cfd30cbc3e
noncomputable def c2249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2249tl c2249tr
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2249t⟩
theorem c2249tl_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tl.values = true := by
  decide +kernel
theorem c2249tr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tr.values = true := by
  decide +kernel
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2249tl c2249tr (by decide +kernel) c2249tl_closed c2249tr_closed
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 1131973467
noncomputable def c2250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cfc3e30cbc3233f803133f4ffc00003fcfff3cfd
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2250t⟩
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  decide +kernel
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 1141573467
noncomputable def c2251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c8cfe00c40000ff0cfd
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2251t⟩
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  decide +kernel
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 16450373487
noncomputable def c2252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7ffc00c43fc0000cfcf3f0ffc
noncomputable def c2252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc3233f7cfd30cbc33
noncomputable def c2252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2252tl c2252tr
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2252t⟩
theorem c2252tl_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tl.values = true := by
  decide +kernel
theorem c2252tr_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tr.values = true := by
  decide +kernel
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2252tl c2252tr (by decide +kernel) c2252tl_closed c2252tr_closed
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 3650373527
noncomputable def c2253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cf4333d03cc403fc000c7c03d3ff00f3c003f00fcc000000f0c000f000cfc
noncomputable def c2253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33c3ff23c0ccfccf0c0cbc3fdf3ff430fd0fcf7c0fdf33f433f2
noncomputable def c2253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249661) c2253tl c2253tr
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2253t⟩
theorem c2253tl_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253tl.values = true := by
  decide +kernel
theorem c2253tr_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253tr.values = true := by
  decide +kernel
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249661) c2253tl c2253tr (by decide +kernel) c2253tl_closed c2253tr_closed
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 16450373527
noncomputable def c2254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331f0f7ffc00c7c31f3f03fc00003c033f0ffc
noncomputable def c2254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfff0c8cf2f3f7ffd30c8ff2
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2254t⟩
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tl.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tr.values = true := by
  decide +kernel
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 1109573547
noncomputable def c2255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03c43f133f43fc000003c0cf0031
noncomputable def c2255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cccce3cc8c0e3c38fce
noncomputable def c2255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2255tl c2255tr
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2255t⟩
theorem c2255tl_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tl.values = true := by
  decide +kernel
theorem c2255tr_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tr.values = true := by
  decide +kernel
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2255tl c2255tr (by decide +kernel) c2255tl_closed c2255tr_closed
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 1125573547
noncomputable def c2256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffef0ccc3233f4ffd33fbffc00c7cfc0003c3c0ff03f1
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2256t⟩
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  decide +kernel
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 1141573547
noncomputable def c2257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330c8cfe3ff83f100003fc00c4cfd
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2257t⟩
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  decide +kernel
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 8770373567
noncomputable def c2258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3233f4ffd30c83fc000003c0cf0031
noncomputable def c2258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333fcf30fcbc33fccfff3
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2258t⟩
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tl.values = true := by
  decide +kernel
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tr.values = true := by
  decide +kernel
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 10050373567
noncomputable def c2259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc323cc8cfd0cf4f3d3ff40310cc40fc00000c00ff0c3d
noncomputable def c2259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fcf3ffcfc330fc8ff2fccfc0f
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2259t⟩
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tl.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tr.values = true := by
  decide +kernel
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 21570373567
noncomputable def c2260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcbc3333fccfd00003fc00c4c32
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2260t⟩
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  decide +kernel
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 22850373567
noncomputable def c2261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233f43fd3ff403100003c00ff0331
noncomputable def c2261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0fc8ff2f0cccff
noncomputable def c2261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2261tl c2261tr
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2261t⟩
theorem c2261tl_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tl.values = true := by
  decide +kernel
theorem c2261tr_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tr.values = true := by
  decide +kernel
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2261tl c2261tr (by decide +kernel) c2261tl_closed c2261tr_closed
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 1109573587
noncomputable def c2262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfd3ff4031000033c0ff03f1
noncomputable def c2262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf30fcff333338fcef0cc0f3
noncomputable def c2262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2262tl c2262tr
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2262t⟩
theorem c2262tl_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tl.values = true := by
  decide +kernel
theorem c2262tr_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tr.values = true := by
  decide +kernel
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2262tl c2262tr (by decide +kernel) c2262tl_closed c2262tr_closed
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 1141573587
noncomputable def c2263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ffbc330fc4cfd00003fc00c4c32
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2263t⟩
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  decide +kernel
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 1093581227
noncomputable def c2264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff100c70310fc70cc0f3300c000000c03333cc
noncomputable def c2264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc33333bcce3f38ffdfff43fd33f7cfdcff4c32
noncomputable def c2264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2264tl c2264tr
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2264t⟩
theorem c2264tl_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tl.values = true := by
  decide +kernel
theorem c2264tr_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tr.values = true := by
  decide +kernel
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2264tl c2264tr (by decide +kernel) c2264tl_closed c2264tr_closed
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 1093581247
noncomputable def c2265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1cfc4ff1c3c7c3103c43f1c0c73cc00c700c0003000c330c31
noncomputable def c2265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333f3bfce333bc32303bccefff73fd3ff7cfd03f4cfd0ff4c32
noncomputable def c2265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2265tl c2265tr
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2265t⟩
theorem c2265tl_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tl.values = true := by
  decide +kernel
theorem c2265tr_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tr.values = true := by
  decide +kernel
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2265tl c2265tr (by decide +kernel) c2265tl_closed c2265tr_closed
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 1093581267
noncomputable def c2266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40fdc3f4ff10fc73f1ffc40310f333cc0330000003300cc333031
noncomputable def c2266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33ff38c330f38ccef338fce003803230c8ffd0ff73fdfff40ce
noncomputable def c2266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2266tl c2266tr
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2266t⟩
theorem c2266tl_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tl.values = true := by
  decide +kernel
theorem c2266tr_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tr.values = true := by
  decide +kernel
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2266tl c2266tr (by decide +kernel) c2266tl_closed c2266tr_closed
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 1093581327
noncomputable def c2267tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f30003130330cccc30f30330033c00cc0000000c00030c003f00
noncomputable def c2267tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fd3cff43cfd3f3f403fd030f430fd0f0c400f103fc4f0fd
noncomputable def c2267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c2267tll c2267tlr
noncomputable def c2267trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf383fce3fcc8300e0f0383c323f0c830320fff4fffd3c0c8f332
noncomputable def c2267trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fffcfff33fc3cffcf33cccff333fc0ccfc33ff0ccff33
noncomputable def c2267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2267trl c2267trr
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2267t⟩
theorem c2267tll_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tll.values = true := by
  decide +kernel
theorem c2267tlr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tlr.values = true := by
  decide +kernel
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c2267tll c2267tlr (by decide +kernel) c2267tll_closed c2267tlr_closed
theorem c2267trl_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267trl.values = true := by
  decide +kernel
theorem c2267trr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267trr.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2267trl c2267trr (by decide +kernel) c2267trl_closed c2267trr_closed
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 1093581367
noncomputable def c2268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfc33f3cccce30c8f323f383fd0fc4cfdcf30000c0330cc00c4ffd
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2268t⟩
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  decide +kernel
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 1093581387
noncomputable def c2269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43f103f4cfdc3333cc000300ccc30031
noncomputable def c2269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf33fccfcf33f38c3330c8f32333bc33
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2269t⟩
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tl.values = true := by
  decide +kernel
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tr.values = true := by
  decide +kernel
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 1093581427
noncomputable def c2270tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfccff3c3cc3f0cfcf00303c00030003000c3c
noncomputable def c2270tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf130c7c31fff0031c0c40f1
noncomputable def c2270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2270tll c2270tlr
noncomputable def c2270trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c2270trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcce3f3bfce303bc0efff4c32f0c8cce
noncomputable def c2270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2270trl c2270trr
noncomputable def c2270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2270tl c2270tr
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2270t⟩
theorem c2270tll_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tll.values = true := by
  decide +kernel
theorem c2270tlr_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tlr.values = true := by
  decide +kernel
theorem c2270tl_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2270tll c2270tlr (by decide +kernel) c2270tll_closed c2270tlr_closed
theorem c2270trl_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270trl.values = true := by
  decide +kernel
theorem c2270trr_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270trr.values = true := by
  decide +kernel
theorem c2270tr_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2270trl c2270trr (by decide +kernel) c2270trl_closed c2270trr_closed
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2270tl c2270tr (by decide +kernel) c2270tl_closed c2270tr_closed
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 1093581447
noncomputable def c2271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d03f4ff10fc73f1ffc4031c0c70fc000303ccff0c31
noncomputable def c2271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef0cfccef0c8cce3f38ffdfff43fd33f7cfdcff4c32
noncomputable def c2271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2271tl c2271tr
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2271t⟩
theorem c2271tl_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tl.values = true := by
  decide +kernel
theorem c2271tr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tr.values = true := by
  decide +kernel
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2271tl c2271tr (by decide +kernel) c2271tl_closed c2271tr_closed
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 1093581467
noncomputable def c2272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f130c7c31cfc73fc00c703c0003000c3f3031
noncomputable def c2272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef0cfcce3038cce3f3bffd30cb3fdf3f43fd3ff7c32
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2272t⟩
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tl.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tr.values = true := by
  decide +kernel
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 1093581547
noncomputable def c2273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf1f0c4cf10fc73fc00c703c0003000c3f0c31
noncomputable def c2273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc33333bcce3f38c32f0c8ffdf3f43fdfff7c0e
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2273t⟩
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tl.values = true := by
  decide +kernel
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tr.values = true := by
  decide +kernel
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 1093581587
noncomputable def c2274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff33f38c32333bc3333f40310fc70fc000303ccff03fd
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2274t⟩
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  decide +kernel
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 1096781207
noncomputable def c2275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd3fc7ff1c0f7cf10fc7031000003133c73f1
noncomputable def c2275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef0ccccef338fcefff4c320ff73fd3ff7c0e
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2275t⟩
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tl.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tr.values = true := by
  decide +kernel
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 1099981207
noncomputable def c2276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffdf3f70fd33f43fdffc73f13fc703100000310fc40fd
noncomputable def c2276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc333f383cecf3bfce33380cec33800e00c8c32c03bcce
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2276t⟩
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tl.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tr.values = true := by
  decide +kernel
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 8783181207
noncomputable def c2277tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f133c7cf13c03f000000c00f000031
noncomputable def c2277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffdf0f40fdffc403d30f4cfd
noncomputable def c2277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2277tll c2277tlr
noncomputable def c2277trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcce3f3bfce3c3bf0e3cc8c0ef038cce
noncomputable def c2277trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cff3cf3f3cccff33c3cfff3
noncomputable def c2277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2277trl c2277trr
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2277t⟩
theorem c2277tll_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tll.values = true := by
  decide +kernel
theorem c2277tlr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tlr.values = true := by
  decide +kernel
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2277tll c2277tlr (by decide +kernel) c2277tll_closed c2277tlr_closed
theorem c2277trl_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277trl.values = true := by
  decide +kernel
theorem c2277trr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277trr.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2277trl c2277trr (by decide +kernel) c2277trl_closed c2277trr_closed
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 21583181207
noncomputable def c2278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f133c7cf13f03fc00000cc0f300031
noncomputable def c2278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffdfcf40fdffc433d3cf4cfd
noncomputable def c2278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2278tll c2278tlr
noncomputable def c2278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcce3f3bfce3c3bf0e3cc8c0ef038cce
noncomputable def c2278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0fff3cf3f3cccff33c3cfff3
noncomputable def c2278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2278trl c2278trr
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2278t⟩
theorem c2278tll_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tll.values = true := by
  decide +kernel
theorem c2278tlr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tlr.values = true := by
  decide +kernel
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2278tll c2278tlr (by decide +kernel) c2278tll_closed c2278tlr_closed
theorem c2278trl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278trl.values = true := by
  decide +kernel
theorem c2278trr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278trr.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2278trl c2278trr (by decide +kernel) c2278trl_closed c2278trr_closed
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 1109581247
noncomputable def c2279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcef0ccc0e0ff4c3233380f10fc430c000000c00c4cfd
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2279t⟩
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  decide +kernel
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 1109581327
noncomputable def c2280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33f38f32333bc333ff4cfd0ff4031000030c0fc4c32
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2280t⟩
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  decide +kernel
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 1109581347
noncomputable def c2281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33f38f32333bc333ff4cfd0ff4031000030c0fc4c32
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2281t⟩
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  decide +kernel
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 1109581367
noncomputable def c2282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3233f43fd3ff43f1000030c00c40fd
noncomputable def c2282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc333cc8cce3f3bc33
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2282t⟩
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tl.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tr.values = true := by
  decide +kernel
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 1109581387
noncomputable def c2283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfd0ff4ffd00c40f1000000c0c303f1
noncomputable def c2283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3ccfce3038f0e3338033
noncomputable def c2283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2283tl c2283tr
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2283t⟩
theorem c2283tl_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tl.values = true := by
  decide +kernel
theorem c2283tr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tr.values = true := by
  decide +kernel
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2283tl c2283tr (by decide +kernel) c2283tl_closed c2283tr_closed
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 1109581447
noncomputable def c2284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf1f0c4cf10fc4f3cfcf3c3c0000c3c0cf0031
noncomputable def c2284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc33333bcce3f38c32f0c8ffdf3f43fdfff7c0e
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2284t⟩
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tl.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tr.values = true := by
  decide +kernel
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 1109581587
noncomputable def c2285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc0f3f3cfc333338fcefcccc320ff4ffd0fc40000cf003133f4f32
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2285t⟩
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  decide +kernel
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 8799181207
noncomputable def c2286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3cfff3f0cccce3f3bf3330c83fd3ff43f1000003133f4f32
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2286t⟩
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  decide +kernel
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 1125581227
noncomputable def c2287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4c31f0c4031cf33fccc0c7ccc03330ccc030000c00000cf0303cc
noncomputable def c2287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffe33f8c32f0cbcfe3ff43fdcff4cfd3fc7ff1f3f7ffd
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2287t⟩
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tl.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tr.values = true := by
  decide +kernel
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 1125581247
noncomputable def c2288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3dffc703dcfc7cf10fc4ff1c0c7fcc00c7c0c0003c00f330cf1
noncomputable def c2288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffe33f8c32f0fbcfe3ff43fdcff4cfd03f70fdf3f7ffd
noncomputable def c2288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2288tl c2288tr
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2288t⟩
theorem c2288tl_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tl.values = true := by
  decide +kernel
theorem c2288tr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tr.values = true := by
  decide +kernel
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2288tl c2288tr (by decide +kernel) c2288tl_closed c2288tr_closed
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 1125581267
noncomputable def c2289tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c2289tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ff100f703d0fc73f1c3c4cf1f3c4ff1
noncomputable def c2289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2289tll c2289tlr
noncomputable def c2289trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ffdfff7032f3f43fd03f70fd33f73fd
noncomputable def c2289trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccffefff8c3333fbcfe30fbc3ec3fb3fe
noncomputable def c2289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2289trl c2289trr
noncomputable def c2289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2289tl c2289tr
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2289t⟩
theorem c2289tll_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tll.values = true := by
  decide +kernel
theorem c2289tlr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tlr.values = true := by
  decide +kernel
theorem c2289tl_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2289tll c2289tlr (by decide +kernel) c2289tll_closed c2289tlr_closed
theorem c2289trl_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289trl.values = true := by
  decide +kernel
theorem c2289trr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289trr.values = true := by
  decide +kernel
theorem c2289tr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2289trl c2289trr (by decide +kernel) c2289trl_closed c2289trr_closed
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2289tl c2289tr (by decide +kernel) c2289tl_closed c2289tr_closed
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 1125581327
noncomputable def c2290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7cccff30031f030f0c000000c3033f0c
noncomputable def c2290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33cc8cfe0ff4ffd30c8ffe
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2290t⟩
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  decide +kernel
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 1125581447
noncomputable def c2291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c43f1f0f7ffc0003c3cf3f0031
noncomputable def c2291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfe3ff8c320ff4ffdfff7c32
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2291t⟩
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tl.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tr.values = true := by
  decide +kernel
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 1125581467
noncomputable def c2292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f43f130f7c3df3f3ffc0003c00f0f0031
noncomputable def c2292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cccfef3f8ffe30cbc320ff4ffdfff7c3e
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2292t⟩
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tl.values = true := by
  decide +kernel
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tr.values = true := by
  decide +kernel
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 1128781207
noncomputable def c2293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffef0ccc323ff7ffd33f8cfdf3f43f10000031f0f43fd
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2293t⟩
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  decide +kernel
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 1131981207
noncomputable def c2294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccffefff8cfef0cbc3ef3fbffd0ff4ffd33f400000c43f1f3f4c32
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2294t⟩
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  decide +kernel
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 1141581227
noncomputable def c2295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbc330ff4c3233f80310fc40cc000000c0f30cfd
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2295t⟩
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  decide +kernel
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 1141581327
noncomputable def c2296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccffe3cc8cfef0ccffd33f43fd00c40000c003cc0fc4c32
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2296t⟩
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  decide +kernel
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 1141581367
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccffe0cc8cfef0cccfd0ff403100003cc0fc4c32
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 1141581387
noncomputable def c2298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfd0ff4ffd00c40f100000cc0f303f1
noncomputable def c2298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30ccff33f3ccffe30f8f3e33fbc33
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2298t⟩
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tl.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tr.values = true := by
  decide +kernel
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 1141581587
noncomputable def c2299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c330fccc3233f8ffe0fc4cfd00003fc00c43fd
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2299t⟩
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  decide +kernel
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 8831181207
noncomputable def c2300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcf3ffcfc3333f8ffefcccc320ff4ffd0fc40000c0003133f4f32
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2300t⟩
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  decide +kernel
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 1093589227
noncomputable def c2301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc320f38031000000c0330cfd
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2301t⟩
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  decide +kernel
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 1093589267
noncomputable def c2302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc00e0f38cfd00000cc00c4c32
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2302t⟩
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  decide +kernel
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 1093589327
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccf320f3bf333ff403133f40cc00003000f30c32
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 1093589447
noncomputable def c2304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc0c4c3130f70fc000003c03f0031
noncomputable def c2304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cf38fceff3b0ce30cbc3203383ce
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2304t⟩
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tl.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tr.values = true := by
  decide +kernel
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 1093589467
noncomputable def c2305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc0c4c31f0c70fc000300003f0031
noncomputable def c2305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff383ce30cbc32303b3ce
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2305t⟩
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tl.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tr.values = true := by
  decide +kernel
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 1093589547
noncomputable def c2306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff1f0c4cf1f3c70fc00c703c000300003f0c31
noncomputable def c2306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef0cfcce0f38fcef0cbc0e33f7cfd30c8cce
noncomputable def c2306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2306tl c2306tr
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2306t⟩
theorem c2306tl_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tl.values = true := by
  decide +kernel
theorem c2306tr_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tr.values = true := by
  decide +kernel
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2306tl c2306tr (by decide +kernel) c2306tl_closed c2306tr_closed
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 8783189207
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cff3cfc33fccfff33cc8ffd30c8031000030033f43ce
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 1109589207
noncomputable def c2308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff30f3bc33fcccffd30c8031000030033f4f32
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2308t⟩
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  decide +kernel
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 2399189207
noncomputable def c2309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8ffd30c80f1000030000c4cfd
noncomputable def c2309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3ffcc3333c383cef0cff33
noncomputable def c2309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2309tl c2309tr
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2309t⟩
theorem c2309tl_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tl.values = true := by
  decide +kernel
theorem c2309tr_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tr.values = true := by
  decide +kernel
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2309tl c2309tr (by decide +kernel) c2309tl_closed c2309tr_closed
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 8799189207
noncomputable def c2310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf3ffcc3330f3bc33fcccc0e30c8f3233f400000c40f13ff4f0e
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2310t⟩
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  decide +kernel
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 15199189207
noncomputable def c2311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f4ffd30f40f100f4f3dff03f00f303c000000c003c00031
noncomputable def c2311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3fffcff33f3cc03ff0cc0ce0f38c0e3cc80f23c38333
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2311t⟩
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tl.values = true := by
  decide +kernel
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tr.values = true := by
  decide +kernel
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 1125589227
noncomputable def c2312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc320ffb3fe00c7031000300c3330cfd
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2312t⟩
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  decide +kernel
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 1125589327
noncomputable def c2313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccf320ffbf333ff403133f4ccc000030c3f30c32
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2313t⟩
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  decide +kernel
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 1125589427
noncomputable def c2314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f003130f7c3c0003c0030f0cfc
noncomputable def c2314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff8ffefff8cfef3f4c3203fbcfe
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2314t⟩
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tl.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tr.values = true := by
  decide +kernel
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 1125589447
noncomputable def c2315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c31f0f7cfc0003c3c33f0031
noncomputable def c2315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefffbcfe30cbc3233f83fe
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2315t⟩
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tl.values = true := by
  decide +kernel
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tr.values = true := by
  decide +kernel
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 1125589467
noncomputable def c2316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f403130f7c3df0f0cfc0003c0030f3cfc
noncomputable def c2316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3fe3ffbffe03f8cfe30cbc32f0fbcfe
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2316t⟩
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tl.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tr.values = true := by
  decide +kernel
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 1125589567
noncomputable def c2317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c83fe00c400033f0cfd
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2317t⟩
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  decide +kernel
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 1128789207
noncomputable def c2318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xffbc3333f400000c4c32
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2318t⟩
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  decide +kernel
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 1131989207
noncomputable def c2319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0cc3fe33fbcfe3ff8c32f0c8cfd0000031f3f7c3e
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2319t⟩
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319t.values = true := by
  decide +kernel
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 4981589207
noncomputable def c2320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c833f20fcf40f310ccf430fd3ff00f3c003f00fcc000000f0c000f000031
noncomputable def c2320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33fcffe3c0ccfccf00ff80cfef33fbcf3ef00fbc33ef03fbc3fe
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2320t⟩
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tl.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tr.values = true := by
  decide +kernel
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 10101589207
noncomputable def c2321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c8cfd3ff4c320cc4c3d00003c000c4f3d
noncomputable def c2321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf303f83fef0cfff3
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2321t⟩
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tl.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tr.values = true := by
  decide +kernel
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 22901589207
noncomputable def c2322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ccff20ffbc3f30c8cfd3ff403100003c00cc4cf2
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2322t⟩
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  decide +kernel
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 8831189207
noncomputable def c2323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8ffd30c83f1000030000c4cfd
noncomputable def c2323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3ffcff330ff8ffef0cfcf3
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2323t⟩
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tl.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tr.values = true := by
  decide +kernel
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 2370397227
noncomputable def c2324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc32f0cc031000000c0330cfd
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2324t⟩
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  decide +kernel
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 2370397287
noncomputable def c2325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc33003ccfd00000cc00c4c32
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2325t⟩
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  decide +kernel
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 2370397327
noncomputable def c2326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc3cffcccf32f0cfcf33ff403133f40cc00003000f30c32
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2326t⟩
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  decide +kernel
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 2370397347
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc7c310cc4f31c33003100030000330c31
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0f0f3cfcf33cbcf2f3f4c32f0cbc33
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 2370397447
noncomputable def c2328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc0c4c3130f70fc000003c03f0031
noncomputable def c2328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30cbc32f0cf0cf
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2328t⟩
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tl.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tr.values = true := by
  decide +kernel
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 2370397487
noncomputable def c2329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc0c4c31f0c70fc000300003f0031
noncomputable def c2329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0f30cbc32f0cc3cf
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2329t⟩
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tl.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tr.values = true := by
  decide +kernel
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 2370397527
noncomputable def c2330tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x46d1b3801571b46ce000000f1b38015603c6ce179580f1b38cad80002a700558015b30000000004032b600001002ad80002a717958015b30
noncomputable def c2330tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d68da3300071e368cc2adc78da3332b71e368cc001c001e330ab700078cc00015b46ce0055d6d1b385e575b46ce32b700078cc
noncomputable def c2330tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620753324856) c2330tlll c2330tllr
noncomputable def c2330tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32b656d14582ad80055160ab646d1458cad91b45160ab656d1458cadc0ada330ab600f1458cadd68da33000702b68cc2adc0ada3332b600f1458
noncomputable def c2330tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb68da6b40029e369ad2af278da6b72bc9e369ad000a001e6b4abc80079ad00000008a040001e36281000168d8a072bc80079ad
noncomputable def c2330tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3484829176920) c2330tlrl c2330tlrr
noncomputable def c2330tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736413051084) c2330tll c2330tlr
noncomputable def c2330trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5582a8cb15e560aa32c57959e28cb1015768a32c5795da28cb1caf20ada6b57958002cb1caf368da6b400282b69ad2af20ada6b40559e28cb1
noncomputable def c2330trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa03c576b2bcd6d15a22af2005568b2bc80155a22af31b4568b2bcc6d15a2caf20001628abc80f15a2caf203c5688abcd6d15a2
noncomputable def c2330trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090058) c2330trll c2330trlr
noncomputable def c2330trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5e5678d991c05580076475e56001d91c0559e36647000003cdc5c00046d3717000b5b4576805580003835e560000e0c00056d3717
noncomputable def c2330trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5e575b4dd9c055c6d37675e571b4dd9c055d6d37675e56000195c05580f37675e5768d991c05582b66475e560ad991d79580f3767
noncomputable def c2330trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23045826119) c2330trrl c2330trrr
noncomputable def c2330tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745346522) c2330trl c2330trr
noncomputable def c2330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737889446317) c2330tl c2330tr
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2b6b46c78d800ad6d18da203c40038000), (unpackWindows 6 3 5 0x32bc95795e5602ac0028000), c2330t⟩
theorem c2330tlll_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330tlll.values = true := by
  decide +kernel
theorem c2330tllr_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330tllr.values = true := by
  decide +kernel
theorem c2330tll_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620753324856) c2330tlll c2330tllr (by decide +kernel) c2330tlll_closed c2330tllr_closed
theorem c2330tlrl_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330tlrl.values = true := by
  decide +kernel
theorem c2330tlrr_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330tlrr.values = true := by
  decide +kernel
theorem c2330tlr_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3484829176920) c2330tlrl c2330tlrr (by decide +kernel) c2330tlrl_closed c2330tlrr_closed
theorem c2330tl_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736413051084) c2330tll c2330tlr (by decide +kernel) c2330tll_closed c2330tlr_closed
theorem c2330trll_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330trll.values = true := by
  decide +kernel
theorem c2330trlr_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330trlr.values = true := by
  decide +kernel
theorem c2330trl_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090058) c2330trll c2330trlr (by decide +kernel) c2330trll_closed c2330trlr_closed
theorem c2330trrl_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330trrl.values = true := by
  decide +kernel
theorem c2330trrr_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330trrr.values = true := by
  decide +kernel
theorem c2330trr_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23045826119) c2330trrl c2330trrr (by decide +kernel) c2330trrl_closed c2330trrr_closed
theorem c2330tr_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745346522) c2330trl c2330trr (by decide +kernel) c2330trl_closed c2330trr_closed
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737889446317) c2330tl c2330tr (by decide +kernel) c2330tl_closed c2330tr_closed
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 2370397567
noncomputable def c2331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32f0c4cfdf3f70fc00c703c000300003f0c31
noncomputable def c2331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cfffcbc33f3c83f23fcbc0f
noncomputable def c2331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2331tl c2331tr
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2331t⟩
theorem c2331tl_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tl.values = true := by
  decide +kernel
theorem c2331tr_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tr.values = true := by
  decide +kernel
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2331tl c2331tr (by decide +kernel) c2331tl_closed c2331tr_closed
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 4949597207
noncomputable def c2332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc3cffccc3cef0cfcf33cc8ffd30c8031000030033f40ce
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2332t⟩
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  decide +kernel
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 4981597207
noncomputable def c2333tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55e635b48015768d6d21725da35b48015698d6d200558015b485c960056d21725a635b485c975b3ed21725812fb485c96fb3ed2000056cfb3000000000400000012fb3000011cbecc1725c72fb48
noncomputable def c2333tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xab902b68ad92e597da2b400282b68ad92e567da2b64b925f68ad2ae567da2b4ab965f68ad000a00262b4ab9000989d92e4002627400059f628100000008a0400025f6281000197d8a04ab925f68ad
noncomputable def c2333tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590721469256) c2333tlll c2333tllr
noncomputable def c2333tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xab90000aa692e40000e08002800058a2ae598e62b64b95a398ad000b98e62b64b966398ad000b68e62b4ab926398ad92e498e62b64b946b68ad000b1ada2b4ab946b68ad000a98e62b4ab95a398ad
noncomputable def c2333tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x24b966397c692e568e5f1800666397c692e498e5f1a4b946b67c6001898e5f180065a397c692e40ad9f1a4b965f67c600180ad9f1a4b925f67c600180025f1a4b900097c692e567d9f1800646b67c6
noncomputable def c2333tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523561724582) c2333tlrl c2333tlrr
noncomputable def c2333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523564566701) c2333tll c2333tlr
noncomputable def c2333trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x24b926355da92e40055768ab926355da92e51cbd768002c72f5da2ae51cbd768ab900155da2ae55b3d76a4b93ecf5da000b5b3d768002becf5da2ae404bd76a4b9012f5da2ae4fb3d76a4b956cf5da
noncomputable def c2333trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x56d16170156000120c000013161792e51cc6b9a4b956d1ae62ae51cc6b99723800048392e4fb46b9a4b90131ae62ae4fb46b9a4b966355da92e568d5768ab966355da2ae404c6b98ab956d1ae6
noncomputable def c2333trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736949917146) c2333trll c2333trlr
noncomputable def c2333trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55da3993f015698e64fd725a63993f01571ada4fc05582b693f5c960ada4fd725c6b693f015797da4fc055d9f693f5c9767da4fc055a5f693f015600264fd725800993f5c9697da4fd725e5f693f
noncomputable def c2333trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1725c7319575c96fb4655d725d6d19575c96000255c055c731ccb5c971cc732d725813195701575b4732c055bed1ccb5c96fb4732c0558131ccb015798e64fd725e63993f5c9604c732d725d6d1ccb
noncomputable def c2333trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590708902207) c2333trrl c2333trrr
noncomputable def c2333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74651159) c2333trl c2333trr
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672331226) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 3 5 0x331cda394c731ad815b65f6b3ec97db31ada354c6a0056398d6d17da204c6397d6cf7d9e04bc0048000), (unpackWindows 6 3 5 0x24b915725c9602ac0028000), c2333t⟩
theorem c2333tlll_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333tlll.values = true := by
  decide +kernel
theorem c2333tllr_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333tllr.values = true := by
  decide +kernel
theorem c2333tll_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590721469256) c2333tlll c2333tllr (by decide +kernel) c2333tlll_closed c2333tllr_closed
theorem c2333tlrl_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333tlrl.values = true := by
  decide +kernel
theorem c2333tlrr_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333tlrr.values = true := by
  decide +kernel
theorem c2333tlr_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523561724582) c2333tlrl c2333tlrr (by decide +kernel) c2333tlrl_closed c2333tlrr_closed
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523564566701) c2333tll c2333tlr (by decide +kernel) c2333tll_closed c2333tlr_closed
theorem c2333trll_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333trll.values = true := by
  decide +kernel
theorem c2333trlr_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333trlr.values = true := by
  decide +kernel
theorem c2333trl_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736949917146) c2333trll c2333trlr (by decide +kernel) c2333trll_closed c2333trlr_closed
theorem c2333trrl_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333trrl.values = true := by
  decide +kernel
theorem c2333trrr_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333trrr.values = true := by
  decide +kernel
theorem c2333trr_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590708902207) c2333trrl c2333trrr (by decide +kernel) c2333trrl_closed c2333trrr_closed
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74651159) c2333trl c2333trr (by decide +kernel) c2333trl_closed c2333trr_closed
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672331226) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 6213597207
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd30c80f1c3c4cfdc0c4c31000300000c7c31
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cf3038033f0cf0cf
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 6245597207
noncomputable def c2335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3fc3330f8033003cc3d33f40310003c0003c4c32
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2335t⟩
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  decide +kernel
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 8770397207
noncomputable def c2336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc3cff0cff33f3ccffd30c8031000030033f4f32
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2336t⟩
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  decide +kernel
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 10050397207
noncomputable def c2337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8ffd30c8f3230f4f3d00000310cc4cfd
noncomputable def c2337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c0cff33c3cfffcfc0ff0cff33f3cff0f
noncomputable def c2337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2337tl c2337tr
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2337t⟩
theorem c2337tl_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tl.values = true := by
  decide +kernel
theorem c2337tr_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tr.values = true := by
  decide +kernel
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2337tl c2337tr (by decide +kernel) c2337tl_closed c2337tr_closed
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 12613597207
noncomputable def c2338tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c31f0c70c00003000cc033c0
noncomputable def c2338tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3230cbc323cc8ffd03c4cfdf3f7ffd
noncomputable def c2338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2338tll c2338tlr
noncomputable def c2338trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30ccff33f3cc033ffc8c0e3c3bc33
noncomputable def c2338trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3cf0f303fc0f0c3ff0f
noncomputable def c2338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2338trl c2338trr
noncomputable def c2338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2338tl c2338tr
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2338t⟩
theorem c2338tll_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tll.values = true := by
  decide +kernel
theorem c2338tlr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tlr.values = true := by
  decide +kernel
theorem c2338tl_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2338tll c2338tlr (by decide +kernel) c2338tll_closed c2338tlr_closed
theorem c2338trl_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338trl.values = true := by
  decide +kernel
theorem c2338trr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338trr.values = true := by
  decide +kernel
theorem c2338tr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2338trl c2338trr (by decide +kernel) c2338trl_closed c2338trr_closed
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2338tl c2338tr (by decide +kernel) c2338tl_closed c2338tr_closed
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 12645597207
noncomputable def c2339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff40f130f4f3df303fc00003c00fc00031
noncomputable def c2339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcf3ffcc0cff0cc3333cc8c3e3cfbf33
noncomputable def c2339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2339tl c2339tr
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2339t⟩
theorem c2339tl_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339tl.values = true := by
  decide +kernel
theorem c2339tr_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339tr.values = true := by
  decide +kernel
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2339tl c2339tr (by decide +kernel) c2339tl_closed c2339tr_closed
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 15170397227
noncomputable def c2340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcc32f0cc3ff00c7031000300c3330cfd
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2340t⟩
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  decide +kernel
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 15170397327
noncomputable def c2341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc3fffcccf32f0cfcf33ff403133f4ccc000030c3f30c32
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2341t⟩
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  decide +kernel
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 15170397427
noncomputable def c2342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f003130f7c3c0003c0030f0cfc
noncomputable def c2342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff3f4c32f0cccff
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2342t⟩
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tl.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tr.values = true := by
  decide +kernel
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 15170397447
noncomputable def c2343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c31f0f7cfc0003c3c33f0031
noncomputable def c2343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30cbc32f0cfcff
noncomputable def c2343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2343tl c2343tr
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2343t⟩
theorem c2343tl_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tl.values = true := by
  decide +kernel
theorem c2343tr_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tr.values = true := by
  decide +kernel
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2343tl c2343tr (by decide +kernel) c2343tl_closed c2343tr_closed
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 15170397487
noncomputable def c2344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f403130f7c3df0f0cfc0003c0030f3cfc
noncomputable def c2344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff30cbc33f0fccff
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2344t⟩
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tl.values = true := by
  decide +kernel
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tr.values = true := by
  decide +kernel
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 15170397527
noncomputable def c2345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc4c3dfff03fc3ff003133f3c3c03f03c00003c0030f3cfc
noncomputable def c2345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffcff2f0ccc3233f7cfd33cbc3f
noncomputable def c2345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2345tl c2345tr
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2345t⟩
theorem c2345tl_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tl.values = true := by
  decide +kernel
theorem c2345tr_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tr.values = true := by
  decide +kernel
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2345tl c2345tr (by decide +kernel) c2345tl_closed c2345tr_closed
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 15170397587
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff30cbc3300c400033f0cfd
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 16450397207
noncomputable def c2347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0cc3ff33f400000c4c32
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2347t⟩
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  decide +kernel
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 19010397207
noncomputable def c2348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc32f0cccfd0000031f3f7c3f
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2348t⟩
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  decide +kernel
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 21570397227
noncomputable def c2349tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55e2281936403d71b000000022816cb0001e151b2c1eaf5402cb0001e15005900f5c6c6c9a7aee4900029ebb9242c9a7aee4900001eaf1000000000040310b000010096200002c70b2c1eaf540
noncomputable def c2349tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x24d480f5dbf962003d5edc05480f5dbf83520000e0db269eaf4aa01520000e0c00000f5797000a7abd228002800048ac41a000122805955ea6e1c41a001ea9658800026d9936557a9b84b269eaf4aa
noncomputable def c2349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671120037) c2349tl c2349tr
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7abc0038000), (unpackWindows 10 3 5 0x1b2c1658936402ca588364d2c9b88340028000), c2349t⟩
theorem c2349tl_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tl.values = true := by
  decide +kernel
theorem c2349tr_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tr.values = true := by
  decide +kernel
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671120037) c2349tl c2349tr (by decide +kernel) c2349tl_closed c2349tr_closed
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 21570397327
noncomputable def c2350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc833133f4ffd3330fcc00003c00c30031
noncomputable def c2350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3ff3fc3fff3cfff33fcbc33fccfc3f
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2350t⟩
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tl.values = true := by
  decide +kernel
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tr.values = true := by
  decide +kernel
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 21570397387
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc833133f4ffd3330fcc00000c00f00031
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fffffc33ffcffcfff3cfff33fcbc33fccfc3f
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 21570397427
noncomputable def c2352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40313ff3ffc0cc4cfcf3f03c00003c00f0f03fc
noncomputable def c2352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc33f0fccf2f3f4c323fc80ff
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2352t⟩
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tl.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tr.values = true := by
  decide +kernel
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 21570397447
noncomputable def c2353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd3ff4331f0f4cfd0ff0ffc00003c033f0031
noncomputable def c2353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cfc3f30c8cf23fc8cff
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2353t⟩
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tl.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tr.values = true := by
  decide +kernel
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 21570397487
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0cccf23fcbc3f33f40310cc4cfc00003c03ff0c32
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 21570397527
noncomputable def c2355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0fffc3333c8ff2f0fccfd00c43310ff00000f00cfc3ff0c32
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2355t⟩
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  decide +kernel
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 21570397587
noncomputable def c2356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0cccf23fcbc3f33f40310cc4cfc00003c03ff0c32
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2356t⟩
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  decide +kernel
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 24149597207
noncomputable def c2357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffcf3f0cff33ffcc3f230c8f3233f40000c000313ff43ce
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2357t⟩
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  decide +kernel
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 1157581327
noncomputable def c2358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc400310c0c400f13c000c00c00000c0000c003c00c
noncomputable def c2358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0330c338f0ce3c0ccf0320c0f400fd0c0c8300e
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2358t⟩
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358tl.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358tr.values = true := by
  decide +kernel
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 8837445387
noncomputable def c2359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccc0f333803330ccc3203cb00c000000c00c40ce
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2359t⟩
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  decide +kernel
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 21637445387
noncomputable def c2360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3203cb0cc00c4c320c3330c000000cc0300cc
noncomputable def c2360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcf33fccfcf330cfc333338fce00cc333
noncomputable def c2360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2360tl c2360tr
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2360t⟩
theorem c2360tl_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tl.values = true := by
  decide +kernel
theorem c2360tr_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tr.values = true := by
  decide +kernel
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2360tl c2360tr (by decide +kernel) c2360tl_closed c2360tr_closed
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 1157581427
noncomputable def c2361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4c31f0c40f1c0f003100030003003031
noncomputable def c2361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc0e333bcce30cbc32f3c403dc0f4c0e
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2361t⟩
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tl.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tr.values = true := by
  decide +kernel
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 1157461527
noncomputable def c2362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c703130c7c31f30303c00030003300031
noncomputable def c2362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc0e333bccefc34c320c3730d3c37c32
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2362t⟩
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tl.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tr.values = true := by
  decide +kernel
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 1157493527
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc70fccff303c0000cc03f0333c
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccfce30c8f32333bc33
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 1157501527
noncomputable def c2364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc70fccff303c0000cc03f0333c
noncomputable def c2364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccfce30c8f32333bc33
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2364t⟩
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tl.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tr.values = true := by
  decide +kernel
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 1157533527
noncomputable def c2365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233380310000cc0c0f033d
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2365t⟩
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365t.values = true := by
  decide +kernel
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 1157541527
noncomputable def c2366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c4c31f0c7cc00003000330303c
noncomputable def c2366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f038ccef338c320cf4f3dfcf7c32
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2366t⟩
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tl.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tr.values = true := by
  decide +kernel
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 8837445587
noncomputable def c2367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc83f2cff003130c80fcc3f033c000303cccf03fc
noncomputable def c2367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0fccff3ffcc0f333cfc330f38fcefccfcf3
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2367t⟩
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tl.values = true := by
  decide +kernel
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tr.values = true := by
  decide +kernel
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 15237445587
noncomputable def c2368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc43fcfff00fc000303cf0f3cfc
noncomputable def c2368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333ffc330fc8cce0f38cf3
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2368t⟩
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tl.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tr.values = true := by
  decide +kernel
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 21637445587
noncomputable def c2369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff33cc3cef0cc3f30fc803130c80fc000303c0ff0cce
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2369t⟩
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  decide +kernel
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 1160693207
noncomputable def c2370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc32333800d0000c0000c700d
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2370t⟩
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  decide +kernel
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 5000773207
noncomputable def c2371tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1cb700003825b960acaee577582b2bb95ba00002a9400002b269501600002a9405582b2bb900000008a05cb70015940badc0056500002801594000000000400000564d1002adc005650000049a2281
noncomputable def c2371tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1775800075701560ac9cdd6e580007575b8e000120dcbb80155cabaee005572805580004832adc005572aeb7000981e000a00260b8ab7000981e000a0001628002d64d58a72dc0026078abb80155ca
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3210219619202) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2a0acab268000), (unpackWindows 11 3 5 0x175ddcbb9577badce5b8ab72eeb5b9602ac0028000), c2371t⟩
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tl.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tr.values = true := by
  decide +kernel
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3210219619202) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 6280773207
noncomputable def c2372tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5482abcbacdb2001f3680028007826000a0001228002d64d48a4e6c001f2e800049a228100000ac9a54002801594000000000400000564d10000000008a040580000a9d
noncomputable def c2372tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a5c005572d39b0000757ce720002c7ca9c8015b2f01520ac9cdf39b0000383cdb20002c7f3670000383ce72001f3680548000383b66c0000e0ed9c8000b1f
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3134386633946) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2a0acab268000), (unpackWindows 8 3 5 0xce736ce736c95394e6c02a40028000), c2372t⟩
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tl.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tr.values = true := by
  decide +kernel
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3134386633946) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 11400773207
noncomputable def c2373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cf43032300f4033130cc4033d000c43cc0cf30330c00000030c003300c031
noncomputable def c2373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00f3cc3f30cecf03830ce3c0cc300ecc0383cf20c3cb30f2cf3c83c0e
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2373t⟩
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373tl.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373tr.values = true := by
  decide +kernel
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c2374M : Machine 4 := unpackMachine4 12680773207
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf23cc80f2cff733dc3f4c32c0f40310cc4cc000000c03f0033d
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf3c3cc0ff03ff0fffcff33f3cc0333338fcef0cc00f
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 24200773207
noncomputable def c2375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4c320cf733dc3f40310cc4cc000000c03f0303d
noncomputable def c2375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffffffcfc3ffcffc33fccccce33c8ff23f3bcf3
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2375t⟩
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tl.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tr.values = true := by
  decide +kernel
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 25480773207
noncomputable def c2376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f23cc8cf2cff733dc3f4c32c0f40310cc4cc000000c03f0033d
noncomputable def c2376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3ffffcfcf30fcfc333338fcefccfc3f
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2376t⟩
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tl.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tr.values = true := by
  decide +kernel
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 8847093207
noncomputable def c2377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cccef0cc00d0000c0000c4c32
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2377t⟩
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  decide +kernel
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 8847109207
noncomputable def c2378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f3338c33f0cc03230c80310000c0000340ce
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2378t⟩
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  decide +kernel
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 15247093207
noncomputable def c2379t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc30320c338f033000c4000d000003000cc000c00d
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2379t⟩
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379t.values = true := by
  decide +kernel
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 21647093207
noncomputable def c2380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338c323cc80310000cc03f0030d
noncomputable def c2380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ffff3f0cff33f3cf03f
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2380t⟩
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tl.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tr.values = true := by
  decide +kernel
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 21647101207
noncomputable def c2381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338c323cc80310000cc03f0030d
noncomputable def c2381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ffff3f0cff33f3cf03f
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2381t⟩
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tl.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tr.values = true := by
  decide +kernel
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 21647133207
noncomputable def c2382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef0cc33d0000cc000c4c32
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2382t⟩
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  decide +kernel
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 2453445227
noncomputable def c2383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7f0c00c4c31c30030c00030000300f0c
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cccef33bc33f0c8cf23cc7f3130cbcf2
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2383t⟩
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tl.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 3733445227
noncomputable def c2384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7f0c00c70310c3330c00000c0c300f0c
noncomputable def c2384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f333bccef0cccf23cc7f3130cbcf2
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2384t⟩
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tl.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tr.values = true := by
  decide +kernel
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 6293445227
noncomputable def c2385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31fc300310cc430c00000c0c300f0c
noncomputable def c2385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033f0cccce30c8cf2f3cbcce
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2385t⟩
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tl.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tr.values = true := by
  decide +kernel
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 8853445227
noncomputable def c2386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c430c3c33f0cc300c0c00030000303c0c
noncomputable def c2386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03fcf2333bcce30cbc320cc4f31fcc4cf2
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2386t⟩
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tl.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tr.values = true := by
  decide +kernel
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 11413445227
noncomputable def c2387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f33c8c0e33380310cc400c00000c00c30c32
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2387t⟩
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  decide +kernel
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 12693445227
noncomputable def c2388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0cccce00cc00f03c833130c830c00000c000c4cf2
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2388t⟩
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  decide +kernel
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 16533445227
noncomputable def c2389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331fc30031f0c430c00000c0c300f0c
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bccef0cccf2fcc4c32f0cbcf2
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2389t⟩
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tl.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 17813445227
noncomputable def c2390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31fc300310cc430c00000c0c300f0c
noncomputable def c2390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffccef0cfcf230cbc3233c8cce
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2390t⟩
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tl.values = true := by
  decide +kernel
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tr.values = true := by
  decide +kernel
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 19093445227
noncomputable def c2391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7f0c00c430c00000c0c300f0c
noncomputable def c2391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffccef0cfcf2fcc4c3233c8cce
noncomputable def c2391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2391tl c2391tr
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2391t⟩
theorem c2391tl_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tl.values = true := by
  decide +kernel
theorem c2391tr_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tr.values = true := by
  decide +kernel
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2391tl c2391tr (by decide +kernel) c2391tl_closed c2391tr_closed
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 21653445227
noncomputable def c2392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f333bc3330c8331ccc4cf200c730c333300c00000c00c33031
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2392t⟩
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  decide +kernel
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 24213445227
noncomputable def c2393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf2333bc3300c433100000c00c30c32
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2393t⟩
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  decide +kernel
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 25493445227
noncomputable def c2394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20cc4c3233c830c00000c00f00031
noncomputable def c2394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f333bc330fcccff
noncomputable def c2394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2394tl c2394tr
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2394t⟩
theorem c2394tl_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tl.values = true := by
  decide +kernel
theorem c2394tr_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tr.values = true := by
  decide +kernel
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2394tl c2394tr (by decide +kernel) c2394tl_closed c2394tr_closed
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 1173445247
noncomputable def c2395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330c8c0e3338031000000c0c300f1
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2395t⟩
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  decide +kernel
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 2453445267
noncomputable def c2396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31fc30031c0c730c00030000c30f0c
noncomputable def c2396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fccef0cf0f230cbc3203c8cce
noncomputable def c2396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2396tl c2396tr
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2396t⟩
theorem c2396tl_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tl.values = true := by
  decide +kernel
theorem c2396tr_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tr.values = true := by
  decide +kernel
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2396tl c2396tr (by decide +kernel) c2396tl_closed c2396tr_closed
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 3733445267
noncomputable def c2397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2333bc3300c7031000030ccc30c32
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2397t⟩
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  decide +kernel
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 6293445267
noncomputable def c2398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c703130c8f0c000030ccc33f0c
noncomputable def c2398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303fcce33cbcf2333b033
noncomputable def c2398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2398tl c2398tr
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2398t⟩
theorem c2398tl_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tl.values = true := by
  decide +kernel
theorem c2398tr_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tr.values = true := by
  decide +kernel
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2398tl c2398tr (by decide +kernel) c2398tl_closed c2398tr_closed
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 8853445267
noncomputable def c2399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce33380f20cc8f320fc803100c800c00003000c30c32
noncomputable def c2399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f3fcfff33c3ff3333cfc333f38c333ccfcf3
noncomputable def c2399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2399tl c2399tr
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2399t⟩
theorem c2399tl_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tl.values = true := by
  decide +kernel
theorem c2399tr_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tr.values = true := by
  decide +kernel
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2399tl c2399tr (by decide +kernel) c2399tl_closed c2399tr_closed
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 11413445267
noncomputable def c2400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0038ccef0ccc32000030c00c40f2
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2400t⟩
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  decide +kernel
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 12693445267
noncomputable def c2401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c033f0cc00f30c80f2000030c00c4cce
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2401t⟩
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  decide +kernel
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 16533445267
noncomputable def c2402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffccef0cf0f2f0c80f2333bc3100c70313c300000c3330cfc30c32
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2402t⟩
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  decide +kernel
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 17813445267
noncomputable def c2403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ff33bc33c3cbc3203c8ccec0c7f0c00c730c000030c3c30c32
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2403t⟩
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  decide +kernel
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 19093445267
noncomputable def c2404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcccef0ccc32000030c00c40f2
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2404t⟩
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  decide +kernel
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 21653445267
noncomputable def c2405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00e333bc3300c4c32000030c03300f2
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2405t⟩
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405t.values = true := by
  decide +kernel
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 24213445267
noncomputable def c2406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33380f20fc80ce00c4c3200003000c30f32
noncomputable def c2406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33ffcf33f3bc33fccfff3
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2406t⟩
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tl.values = true := by
  decide +kernel
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tr.values = true := by
  decide +kernel
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 25493445267
noncomputable def c2407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3f330fccff33380f20fc8031000030c30cbc33
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2407t⟩
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407t.values = true := by
  decide +kernel
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 2453445287
noncomputable def c2408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c80f2f0c703130c4c32fc3330c3c3300c00030000c30031
noncomputable def c2408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f0f3f0cc0f3303cccef338ff20fcb3f2ffc8033
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2408t⟩
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tl.values = true := by
  decide +kernel
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tr.values = true := by
  decide +kernel
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 6293445287
noncomputable def c2409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f233c80f2c3cbcf2c0c7f0c00c730c000030c3c30c32
noncomputable def c2409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc3cf00ff03f033f0cfcceffc8cce00cc0f3
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2409t⟩
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tl.values = true := by
  decide +kernel
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tr.values = true := by
  decide +kernel
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 8853445287
noncomputable def c2410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf333bc3303ccc32000030c00c43f2
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2410t⟩
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  decide +kernel
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 11413445287
noncomputable def c2411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33383f20c38c32000030c00c4f32
noncomputable def c2411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fff3333fcf3f0cff3303cc3f3
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2411t⟩
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tl.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tr.values = true := by
  decide +kernel
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 12693445287
noncomputable def c2412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f0cc3f23338fce30c8f32000030c00c40f2
noncomputable def c2412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccfffcc00f03cfcf30fccc0f
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2412t⟩
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tl.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tr.values = true := by
  decide +kernel
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 17813445287
noncomputable def c2413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f230cbc3233c8f0cfc33c0c0000c0c0c30031
noncomputable def c2413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc0f3c3cfc3ff33b033ffcbc0e333bc33
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2413t⟩
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tl.values = true := by
  decide +kernel
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tr.values = true := by
  decide +kernel
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 19093445287
noncomputable def c2414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c320fcbf0c000030c3c30031
noncomputable def c2414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fc0f3333bccef0cf0f3
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2414t⟩
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tl.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tr.values = true := by
  decide +kernel
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 24213445287
noncomputable def c2415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce3cc83f2333803100003000c30c32
noncomputable def c2415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffff333ffcf3f0cff3303cc3f3
noncomputable def c2415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2415tl c2415tr
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2415t⟩
theorem c2415tl_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tl.values = true := by
  decide +kernel
theorem c2415tr_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tr.values = true := by
  decide +kernel
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2415tl c2415tr (by decide +kernel) c2415tl_closed c2415tr_closed
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 25493445287
noncomputable def c2416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff03cc3f333fc3f23338031000030c30cbc33
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2416t⟩
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416t.values = true := by
  decide +kernel
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 1173445327
noncomputable def c2417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccfcef0cff3330c8f32000030c00c4cce
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2417t⟩
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  decide +kernel
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 1173445347
noncomputable def c2418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccfcef0cff3330c8f32000030c00c4cce
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2418t⟩
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418t.values = true := by
  decide +kernel
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 1173445367
noncomputable def c2419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc333f38c333ccc0ce30c8f3200c40000c0030c00c8cce
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2419t⟩
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419t.values = true := by
  decide +kernel
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 2453445387
noncomputable def c2420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc3300c0c3330ccc030c000030000c033c0
noncomputable def c2420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8c32f0c8f32f0c4f31cf3003130c7f31
noncomputable def c2420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c2420tll c2420tlr
noncomputable def c2420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cffce00ccc33333bccef3cbff20338fce
noncomputable def c2420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0ffccfcf3ffcfc0f
noncomputable def c2420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2420trl c2420trr
noncomputable def c2420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2420tl c2420tr
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2420t⟩
theorem c2420tll_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tll.values = true := by
  decide +kernel
theorem c2420tlr_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tlr.values = true := by
  decide +kernel
theorem c2420tl_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c2420tll c2420tlr (by decide +kernel) c2420tll_closed c2420tlr_closed
theorem c2420trl_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420trl.values = true := by
  decide +kernel
theorem c2420trr_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420trr.values = true := by
  decide +kernel
theorem c2420tr_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2420trl c2420trr (by decide +kernel) c2420trl_closed c2420trr_closed
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2420tl c2420tr (by decide +kernel) c2420tl_closed c2420tr_closed
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 6293445387
noncomputable def c2421tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3a60dbd201ee04cef4a97b8009bd2bd2e0026f48f7b8009bd2bdee0026f48002800058a000a00260b8000000228100000000400000013071400010724e0af7a0009bd2
noncomputable def c2421tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf7a00099c33dee002693c07b8130a37bdee000289c003a60ea2701e804c1aeef7a0000a27bd2e000289ef7a0000483bd28000120e97a00004830000983920e97b8000a27
noncomputable def c2421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232643) c2421tl c2421tr
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26098380048000), (unpackWindows 9 3 5 0x5ef7a5ee7bdef4b80f7bde8001c0028000), c2421t⟩
theorem c2421tl_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421tl.values = true := by
  decide +kernel
theorem c2421tr_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421tr.values = true := by
  decide +kernel
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232643) c2421tl c2421tr (by decide +kernel) c2421tl_closed c2421tr_closed
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 8853445387
noncomputable def c2422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3fff3303ff3300cfc33f3cccce3cc80f200c4000003030c30c8fce
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2422t⟩
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422t.values = true := by
  decide +kernel
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 11413445387
noncomputable def c2423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3fff3303ff3300cfc33f3cccce03c800e30c80000c300313cc8fce
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2423t⟩
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  decide +kernel
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 12693445387
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c00f303fcf3f0cff33ffccfce03c8cce30c80000c300313cc8033
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 16533445387
noncomputable def c2425tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800058a9d4a0026079b3b81306b99d4a0000e0800041c93826cea0000a0400000022810000000040000001307146cea04c1c5007a81306b9
noncomputable def c2425tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb66983af5eed98000aa7000e983aa9ead9a60ebd70156000120c000260e4833d5a002670a77680099c2a94e000120ead98000aa7
noncomputable def c2425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671127598) c2425tl c2425tr
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26098380048000), (unpackWindows 11 3 5 0xd9ddb3a80f5bb6756ce7769ead000f3a940028000), c2425t⟩
theorem c2425tl_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tl.values = true := by
  decide +kernel
theorem c2425tr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tr.values = true := by
  decide +kernel
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671127598) c2425tl c2425tr (by decide +kernel) c2425tl_closed c2425tr_closed
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 17813445387
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3bff2f0380f23ccbf32f3c8c32fc300310c300003033c0c3c33c32
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0fc03f30fcf3ff3cfc33fccffcef338fce00cfff3
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 19093445387
noncomputable def c2427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffccc033f0cfcf33338f3203c8031000030c30c8fce
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2427t⟩
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  decide +kernel
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 21653445387
noncomputable def c2428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338f3203c8031000030c0330c32
noncomputable def c2428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffff330fff3300cfc330ccfcf3
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2428t⟩
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tl.values = true := by
  decide +kernel
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tr.values = true := by
  decide +kernel
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 24213445387
noncomputable def c2429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338f3203c803100003000c30c32
noncomputable def c2429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffff330fff333f38033f0cfcf3
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2429t⟩
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tl.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tr.values = true := by
  decide +kernel
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 25493445387
noncomputable def c2430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3f23338fce30c8f32000030c00c40f2
noncomputable def c2430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ffffccc3ffccfcf30fccf3f
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2430t⟩
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tl.values = true := by
  decide +kernel
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tr.values = true := by
  decide +kernel
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 1173461427
noncomputable def c2431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccef0ccc32003430d303833c00c4cc00000c0000f00f1
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2431t⟩
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  decide +kernel
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 1173493427
noncomputable def c2432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccce3f3bf3330c80310c34fc00000cc00cf0f32
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2432t⟩
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  decide +kernel
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 1173501427
noncomputable def c2433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccce3f3bf3330c80310c34fc00000cc00cf0f32
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2433t⟩
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  decide +kernel
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 1173509427
noncomputable def c2434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c430d00c8fc00000300330033c
noncomputable def c2434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc330338cce3f3bc33
noncomputable def c2434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2434tl c2434tr
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2434t⟩
theorem c2434tl_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tl.values = true := by
  decide +kernel
theorem c2434tr_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tr.values = true := by
  decide +kernel
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2434tl c2434tr (by decide +kernel) c2434tl_closed c2434tr_closed
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 1173533427
noncomputable def c2435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233380310000cc00cf033d
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2435t⟩
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435t.values = true := by
  decide +kernel
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 1173541427
noncomputable def c2436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c4cf13cf3f3c00c4c3cf0f0cc00003c00f30033c
noncomputable def c2436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef0cfc32f038cce3cf7f3d30f7c3d0cf4c32
noncomputable def c2436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2436tl c2436tr
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2436t⟩
theorem c2436tl_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tl.values = true := by
  decide +kernel
theorem c2436tr_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tr.values = true := by
  decide +kernel
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2436tl c2436tr (by decide +kernel) c2436tl_closed c2436tr_closed
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 1173557427
noncomputable def c2437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3200c433d30c8fc00000300330033c
noncomputable def c2437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff330f38fcef0cccf3
noncomputable def c2437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2437tl c2437tr
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2437t⟩
theorem c2437tl_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437tl.values = true := by
  decide +kernel
theorem c2437tr_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437tr.values = true := by
  decide +kernel
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2437tl c2437tr (by decide +kernel) c2437tl_closed c2437tr_closed
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 1173581427
noncomputable def c2438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf433c00c40f13300fc00000c003c0003c
noncomputable def c2438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33c38cce30c8f323038fce
noncomputable def c2438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2438tl c2438tr
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2438t⟩
theorem c2438tl_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438tl.values = true := by
  decide +kernel
theorem c2438tr_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438tr.values = true := by
  decide +kernel
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2438tl c2438tr (by decide +kernel) c2438tl_closed c2438tr_closed
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 1173445447
noncomputable def c2439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccccef33bc32f3c4c32f03bc31fcf00310cf000030f3c3c3cf0cf1
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2439t⟩
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  decide +kernel
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 2453445467
noncomputable def c2440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fccef0cfcf2f0c8cf2333bc3100c4c313cf0000c00033cfcf0c32
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2440t⟩
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  decide +kernel
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 3733445467
noncomputable def c2441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f3338cf2f3cbccec0c7f3c00c733c000033c3cf0c32
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2441t⟩
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441t.values = true := by
  decide +kernel
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 6293445467
noncomputable def c2442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03fccef3c8ccec0cc03130c8f3c000033cfcf0cf2
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2442t⟩
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  decide +kernel
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 8853445467
noncomputable def c2443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff33bc33f3cbc3233c8cce00c4f3cfcf3c3c0000c3c0cf0c32
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2443t⟩
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  decide +kernel
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 11413445467
noncomputable def c2444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc0e333bc3300c4c32000003c0cf0cf2
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2444t⟩
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  decide +kernel
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 12693445467
noncomputable def c2445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f00cfc33003c0f233c8031000033c30c8cce
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2445t⟩
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  decide +kernel
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 16533445467
noncomputable def c2446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f3338cf2f3cbcce30c8031f0c4f3c000033cfcf3c32
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2446t⟩
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446t.values = true := by
  decide +kernel
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 17813445467
noncomputable def c2447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccce33cbcf2f33803130c8f3c000033cfcf3c32
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2447t⟩
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  decide +kernel
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 19093445467
noncomputable def c2448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3ff3c8ccef33803130c8f3c000033cfcf0cf2
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2448t⟩
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  decide +kernel
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 21653445467
noncomputable def c2449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31fcf0cfcf3f033c0000c3cf0f0f3c
noncomputable def c2449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffccef0cfc0ef0c8cf2f3c8cce
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2449t⟩
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tl.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tr.values = true := by
  decide +kernel
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 24213445467
noncomputable def c2450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcccef0ccc32000033c00c4cf2
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2450t⟩
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  decide +kernel
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 25493445467
noncomputable def c2451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fccce0fc8ff230c80000cf003133cbc33
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2451t⟩
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  decide +kernel
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 1173445487
noncomputable def c2452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fcccfcef0cccf33338c323cc833c000030000c43ce
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2452t⟩
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  decide +kernel
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 6293445527
noncomputable def c2453tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xacaa001eb2a55a8007aca000a001dc9805480f1aaa4d64001eb2800039a2281000a000122800000ee694000000004000001dcd10000000008a040029dcd48a
noncomputable def c2453tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9500078bb2a6a001e51e55a800091fad6a000247c05480ee537ad640000e0d359000091f01520000e0eb29000038395640000e0eb2a800091f
noncomputable def c2453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979230939850) c2453tl c2453tr
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1dc77340038000), (unpackWindows 8 3 5 0xad6b2ad6b2a95354d6402a40028000), c2453t⟩
theorem c2453tl_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tl.values = true := by
  decide +kernel
theorem c2453tr_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tr.values = true := by
  decide +kernel
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979230939850) c2453tl c2453tr (by decide +kernel) c2453tl_closed c2453tr_closed
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 8853445527
noncomputable def c2454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc80fc00c433130f033c00000c00f00f3c
noncomputable def c2454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0ff0cff333fc8cce3f3bcf3
noncomputable def c2454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2454tl c2454tr
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2454t⟩
theorem c2454tl_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tl.values = true := by
  decide +kernel
theorem c2454tr_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tr.values = true := by
  decide +kernel
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2454tl c2454tr (by decide +kernel) c2454tl_closed c2454tr_closed
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 11413445527
noncomputable def c2455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff23038c323cc8cf20cf003100000c000f0331
noncomputable def c2455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf33338fcef0cfff3
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2455t⟩
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tl.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tr.values = true := by
  decide +kernel
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 12693445527
noncomputable def c2456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3338fce03c8cf23fc833130c833c00000c000c4f32
noncomputable def c2456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c2456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2456tl c2456tr
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2456t⟩
theorem c2456tl_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tl.values = true := by
  decide +kernel
theorem c2456tr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tr.values = true := by
  decide +kernel
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2456tl c2456tr (by decide +kernel) c2456tl_closed c2456tr_closed
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 17813445527
noncomputable def c2457tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cf0f3cfcf0c3c00000c00f03c3c
noncomputable def c2457tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf320cc4c32f0cbffcf3f03fc3ff0031
noncomputable def c2457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2457tll c2457tlr
noncomputable def c2457trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcefc38ccef33bff233cbcf23fcbc0e
noncomputable def c2457trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c2457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c2457trl c2457trr
noncomputable def c2457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2457tl c2457tr
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2457t⟩
theorem c2457tll_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tll.values = true := by
  decide +kernel
theorem c2457tlr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tlr.values = true := by
  decide +kernel
theorem c2457tl_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2457tll c2457tlr (by decide +kernel) c2457tll_closed c2457tlr_closed
theorem c2457trl_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457trl.values = true := by
  decide +kernel
theorem c2457trr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457trr.values = true := by
  decide +kernel
theorem c2457tr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c2457trl c2457trr (by decide +kernel) c2457trl_closed c2457trr_closed
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2457tl c2457tr (by decide +kernel) c2457tl_closed c2457tr_closed
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 19093445527
noncomputable def c2458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3200c43313ff3cfc0ff3ffc03f0f3cfcf03c000000c00cf0cfc
noncomputable def c2458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3ff0ccfceff38cce33c8ff2f33bf33
noncomputable def c2458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2458tl c2458tr
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2458t⟩
theorem c2458tl_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tl.values = true := by
  decide +kernel
theorem c2458tr_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tr.values = true := by
  decide +kernel
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2458tl c2458tr (by decide +kernel) c2458tl_closed c2458tr_closed
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 21653445527
noncomputable def c2459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc8ffc00c43310cf0cfc00000c00f003fc
noncomputable def c2459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3ff0cff333fc8cce3f3bcf3
noncomputable def c2459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2459tl c2459tr
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2459t⟩
theorem c2459tl_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tl.values = true := by
  decide +kernel
theorem c2459tr_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tr.values = true := by
  decide +kernel
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2459tl c2459tr (by decide +kernel) c2459tl_closed c2459tr_closed
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 24213445527
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8f3233c803100000c00cf0331
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf33f3bc33fccfff3
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 25493445527
noncomputable def c2461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3338fce33c83f23fc833130c833c00000c000c4f32
noncomputable def c2461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffffcfc3ffccfcf30fcff3f
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2461t⟩
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tl.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tr.values = true := by
  decide +kernel
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 1173445547
noncomputable def c2462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33f38f0e333bc333cc80f130c833c000003c00c4c0e
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2462t⟩
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  decide +kernel
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 2453445567
noncomputable def c2463tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf303c0cf333ccc030c000030000c033c0
noncomputable def c2463tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbf3130cbc3230c7c31c3f33fc00c4f31
noncomputable def c2463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2463tll c2463tlr
noncomputable def c2463trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff38ccef338fce3fcbff203c8cf2f3c80ce
noncomputable def c2463trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0ffccfcf3ffcfc0f
noncomputable def c2463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2463trl c2463trr
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2463t⟩
theorem c2463tll_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tll.values = true := by
  decide +kernel
theorem c2463tlr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tlr.values = true := by
  decide +kernel
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2463tll c2463tlr (by decide +kernel) c2463tll_closed c2463tlr_closed
theorem c2463trl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463trl.values = true := by
  decide +kernel
theorem c2463trr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463trr.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2463trl c2463trr (by decide +kernel) c2463trl_closed c2463trr_closed
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 3733445567
noncomputable def c2464tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f20c3cb30f20c0c8c0f1f03c73032000c4c33cf0cf3c03c00000c03c00cf3c031
noncomputable def c2464tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30ffc03cf0333c03c330f0c33bfcf2cc03b3cf2033c83cf23f3cb30ce
noncomputable def c2464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2464tl c2464tr
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2464t⟩
theorem c2464tl_closed : every (GhostNGram.checkLocal c2464M c2464S 2) c2464tl.values = true := by
  decide +kernel
theorem c2464tr_closed : every (GhostNGram.checkLocal c2464M c2464S 2) c2464tr.values = true := by
  decide +kernel
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 2) c2464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2464tl c2464tr (by decide +kernel) c2464tl_closed c2464tr_closed
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 6293445567
noncomputable def c2465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc833f2ccfc8fcf2fc3c80cf2ff3cb30f2f03c830f2000c4000000cf3c33c0c0c8f0f2
noncomputable def c2465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33ff30f3c33ff00fcc03cf00f0cc3fc0f33c0ccc0f3300cc30cecc33b0033f00cfc00f
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2465t⟩
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tl.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tr.values = true := by
  decide +kernel
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 8853445567
noncomputable def c2466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fffccc0ffcccfcef0cfcf303c8c323cc833c000003c00c4cce
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2466t⟩
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  decide +kernel
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 11413445567
noncomputable def c2467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fffccc0ffcccfcef0cfcf30038f3203c8031000033c30c8cce
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2467t⟩
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  decide +kernel
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 12693445567
noncomputable def c2468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c00f303fcf3f0cff33ffccfce03c8cce30c80000cf00313cc8033
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2468t⟩
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  decide +kernel
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 16533445567
noncomputable def c2469t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0330ccfc0cf2fc03830ce000c4f0f100000f03c00cf03032
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2469t⟩
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469t.values = true := by
  decide +kernel
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 17813445567
noncomputable def c2470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03bcf2ffcbf32f0c8f3203c80313cf3f3cf0f00000c00c3c0cf0c32
noncomputable def c2470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0ffff330fcf3ffccffcef0cfcce0338cce3f3bcf3
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2470t⟩
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tl.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tr.values = true := by
  decide +kernel
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 19093445567
noncomputable def c2471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff33338f3203c8031000033c30c8fce
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2471t⟩
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  decide +kernel
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 21653445567
noncomputable def c2472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f230c8f3203c83fc000033c03f0031
noncomputable def c2472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33ffcf33f3bc33fccfff3
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2472t⟩
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tl.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tr.values = true := by
  decide +kernel
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 24213445567
noncomputable def c2473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffff330fff333f3bc33f3cc0ce3cc80f200c40000c0033c30c8cce
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2473t⟩
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  decide +kernel
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 25493445567
noncomputable def c2474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3f23338fce30c8f32000033c00c40f2
noncomputable def c2474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcc3ff3cc3f3ffccf3f
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2474t⟩
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tl.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tr.values = true := by
  decide +kernel
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 2453445587
noncomputable def c2475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf320fcb3fc00c4c320cf333c0000300c0f30fc
noncomputable def c2475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcf33fcfff3fccc0f30f38fcef0cccf3
noncomputable def c2475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2475tl c2475tr
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2475t⟩
theorem c2475tl_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475tl.values = true := by
  decide +kernel
theorem c2475tr_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475tr.values = true := by
  decide +kernel
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2475tl c2475tr (by decide +kernel) c2475tl_closed c2475tr_closed
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 6293445587
noncomputable def c2476tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa5ee0026f4af7b8009bd2a5e80026f48f4b8009bd2bd2e0026f48002800058a000a00260b80000002281000000004000000130794000107a4e0807a0133bb2
noncomputable def c2476tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3d18002670cf4b8009a4fbdee000289c003a60fa2701e804c18fe97a0000a27bd2e000289ef7a0000483bd28000120e97a00004830000983d20e97b8000a27
noncomputable def c2476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232643) c2476tl c2476tr
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x260983c0048000), (unpackWindows 9 3 5 0x5ef7a5ef7a5cf4bd2f401e8001c0028000), c2476t⟩
theorem c2476tl_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tl.values = true := by
  decide +kernel
theorem c2476tr_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tr.values = true := by
  decide +kernel
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232643) c2476tl c2476tr (by decide +kernel) c2476tl_closed c2476tr_closed
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 8853445587
noncomputable def c2477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccf03cfc33fccfcf33338f320fc8031000033c30c8fce
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2477t⟩
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477t.values = true := by
  decide +kernel
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 11413445587
noncomputable def c2478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fff3333c0f3f0cff33f3cccce0fc830e30c80000cf00313cc8fce
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2478t⟩
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  decide +kernel
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 12693445587
noncomputable def c2479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3f23338fce30c8f32000033c00c40f2
noncomputable def c2479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccfffcc00ffccc0f3f3ccc0f
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2479t⟩
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tl.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tr.values = true := by
  decide +kernel
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 15253445587
noncomputable def c2480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32fff003130cbf3c0003c3c0cf3cfc
noncomputable def c2480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3cfff333fff333338fcef0cc0f3
noncomputable def c2480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2480tl c2480tr
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2480t⟩
theorem c2480tl_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tl.values = true := by
  decide +kernel
theorem c2480tr_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tr.values = true := by
  decide +kernel
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2480tl c2480tr (by decide +kernel) c2480tl_closed c2480tr_closed
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 17813445587
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf038f0e3cc83f23038f3c00c4c3c000003c0cf0c32
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3cfff303ffc33fcccfce333bcceff380f3
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 19093445587
noncomputable def c2482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef0cfcce0fc8cce3f3803130c8f3c000033cfcf0f32
noncomputable def c2482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03fccfff3ffc3f3cffff303cfcf330fff3f
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2482t⟩
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tl.values = true := by
  decide +kernel
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tr.values = true := by
  decide +kernel
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 21653445587
noncomputable def c2483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338f320fc8031000033c0ff0c32
noncomputable def c2483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffff333ffcf3f0cff3303cc3f3
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2483t⟩
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tl.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tr.values = true := by
  decide +kernel
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 24213445587
noncomputable def c2484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338f320fc803100003000cf0c32
noncomputable def c2484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffff333fc0f33f3bc33fccfcf3
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2484t⟩
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tl.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tr.values = true := by
  decide +kernel
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 25493445587
noncomputable def c2485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f383f23338c32000033c00c4f32
noncomputable def c2485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f3fccc0f3f3cfff3
noncomputable def c2485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2485tl c2485tr
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2485t⟩
theorem c2485tl_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tl.values = true := by
  decide +kernel
theorem c2485tr_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tr.values = true := by
  decide +kernel
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2485tl c2485tr (by decide +kernel) c2485tl_closed c2485tr_closed
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 2456653207
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc7c310cc4f31c30003100030000300c31
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cccef33bc33f0c8cf23c37f0d30cbcf2
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 3736653207
noncomputable def c2487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc373313cc7f3100c703100000c0c300331
noncomputable def c2487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f333bccef0cccf23c37f0d30cbcf2
noncomputable def c2487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2487tl c2487tr
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2487t⟩
theorem c2487tl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tl.values = true := by
  decide +kernel
theorem c2487tr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tr.values = true := by
  decide +kernel
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2487tl c2487tr (by decide +kernel) c2487tl_closed c2487tr_closed
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 15256653207
noncomputable def c2488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc4c0df0c43313cc70c000c7c0000030000300c31
noncomputable def c2488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffcf2333bcce30cbc320c34f0dfc34cf2
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2488t⟩
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tl.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tr.values = true := by
  decide +kernel
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 16536653207
noncomputable def c2489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0cc4f31fcc403100000c0c303c31
noncomputable def c2489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bccef0cccf2fc34c32f0cbcf2
noncomputable def c2489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2489tl c2489tr
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2489t⟩
theorem c2489tl_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tl.values = true := by
  decide +kernel
theorem c2489tr_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tr.values = true := by
  decide +kernel
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2489tl c2489tr (by decide +kernel) c2489tl_closed c2489tr_closed
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 1176661207
noncomputable def c2490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330c8c0e333800d000003103c430d
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2490t⟩
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  decide +kernel
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 2456669207
noncomputable def c2491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0df0c430dcc37031000300000c4c31
noncomputable def c2491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fccef0cf0f230cbc3203c8cce
noncomputable def c2491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2491tl c2491tr
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2491t⟩
theorem c2491tl_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tl.values = true := by
  decide +kernel
theorem c2491tr_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tr.values = true := by
  decide +kernel
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2491tl c2491tr (by decide +kernel) c2491tl_closed c2491tr_closed
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 15256669207
noncomputable def c2492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0d0c34c0df03730d3cc4331ccc40310003c00c0c7f31
noncomputable def c2492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcc33333bccef0cfcf2033b0f230c80f233cb0ce
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2492t⟩
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tl.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tr.values = true := by
  decide +kernel
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 1176693207
noncomputable def c2493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccfcef0cff3330c8f3200000310c34cce
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2493t⟩
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493t.values = true := by
  decide +kernel
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 1176701207
noncomputable def c2494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccfcef0cff3330c8f3200000310c34cce
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2494t⟩
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  decide +kernel
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 2456709207
noncomputable def c2495tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcaec983e500b5b260f9402d6cc8325032bb3e0c9402d6cf8325032bb260c9402d6c98325032bb0009940000000004032bb00001002d6c00265032bb320c940
noncomputable def c2495tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17958132cd9ae5604cb36400041906155e56000b366b958002cd900000008a0400041f02812d6cc83e5032bb3e0f9402d6cf83e5000000130615
noncomputable def c2495tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486223759680) c2495tlll c2495tllr
noncomputable def c2495tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16b0641995795c1f0665ae5604c1995795c190665ae570641996b95c1f2cd9016b07cb36405ac192cd95e57064b366b95c192cd95e5707cb3657958130665
noncomputable def c2495tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32bca60c82e2d7298320b8000320f81e000a00260bb2bc800982e000a000162b2bc800058a016b07c1994000260c3820000c830e08000260f81e
noncomputable def c2495tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2995137742437) c2495tlrl c2495tlrr
noncomputable def c2495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24294665433) c2495tll c2495tlr
noncomputable def c2495trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac83eb08002be0fac2caf2f83e0b8b5cbe0f82e000a983eb08b5ca60f82ecaf2c83e0b8b5cbe0c82e2d72c8320bb2bcbe0c82ecaf2983e0b8b5cb20f82e
noncomputable def c2495trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32bcb20f5ca2d72c83d728b5cbe0c5cacaf2983d728b5ca60f5cacaf2c831728b5cb20c5ca2d72002572b2bca60c5ca2d72983172b2bcbe0c5ca
noncomputable def c2495trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486573958602) c2495trll c2495trlr
noncomputable def c2495trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf0641ecd795c1907b3000e04c1ecd79581307b3ae5604c1ecd79580004835e560002c9c002be0c8562d72f83d728002b20c8560156000120eb958000b27
noncomputable def c2495trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b95c1f0b3f016b07c2cfeb95c190b3f016b0642cfd795c1f0b3fae5604c2cfc05a8130b3f5e5707c1eceb95c1f07b35e5604c2cfd795c190b3f
noncomputable def c2495trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2995137349555) c2495trrl c2495trrr
noncomputable def c2495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486638994890) c2495trl c2495trr
noncomputable def c2495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486626400302) c2495tl c2495tr
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x107c20c801307c1ec83d307be0c641898300048000), (unpackWindows 7 3 5 0x5ae72bc80b5ae56bcac0028000), c2495t⟩
theorem c2495tlll_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tlll.values = true := by
  decide +kernel
theorem c2495tllr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tllr.values = true := by
  decide +kernel
theorem c2495tll_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486223759680) c2495tlll c2495tllr (by decide +kernel) c2495tlll_closed c2495tllr_closed
theorem c2495tlrl_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tlrl.values = true := by
  decide +kernel
theorem c2495tlrr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tlrr.values = true := by
  decide +kernel
theorem c2495tlr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2995137742437) c2495tlrl c2495tlrr (by decide +kernel) c2495tlrl_closed c2495tlrr_closed
theorem c2495tl_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24294665433) c2495tll c2495tlr (by decide +kernel) c2495tll_closed c2495tlr_closed
theorem c2495trll_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495trll.values = true := by
  decide +kernel
theorem c2495trlr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495trlr.values = true := by
  decide +kernel
theorem c2495trl_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486573958602) c2495trll c2495trlr (by decide +kernel) c2495trll_closed c2495trlr_closed
theorem c2495trrl_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495trrl.values = true := by
  decide +kernel
theorem c2495trrr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495trrr.values = true := by
  decide +kernel
theorem c2495trr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2995137349555) c2495trrl c2495trrr (by decide +kernel) c2495trrl_closed c2495trrr_closed
theorem c2495tr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486638994890) c2495trl c2495trr (by decide +kernel) c2495trl_closed c2495trr_closed
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486626400302) c2495tl c2495tr (by decide +kernel) c2495tl_closed c2495tr_closed
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 15256709207
noncomputable def c2496tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc7fcc0000c7f30000003f000ff003f0c0
noncomputable def c2496tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c83032030c8f30d3c034fc0d00c340032
noncomputable def c2496tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c2496tll c2496tlr
noncomputable def c2496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccfcf03f3f0fc33330f0ccfc333cccc3033033383cce003383cf20c0383c0e0c338f033
noncomputable def c2496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2496tl c2496tr
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2496t⟩
theorem c2496tll_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496tll.values = true := by
  decide +kernel
theorem c2496tlr_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496tlr.values = true := by
  decide +kernel
theorem c2496tl_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c2496tll c2496tlr (by decide +kernel) c2496tll_closed c2496tlr_closed
theorem c2496tr_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496tr.values = true := by
  decide +kernel
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2496tl c2496tr (by decide +kernel) c2496tl_closed c2496tr_closed
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 2456717207
noncomputable def c2497tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30d0cc340c31000c430310f0c4c30003c00cc0000000c00000c00cf00
noncomputable def c2497tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc338f0ce0fcc8ff32003c8fc320ccc8f0320fc3430320f0c8f332
noncomputable def c2497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c2497tll c2497tlr
noncomputable def c2497trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff333030ccfc33ff0ccffce3c0ccf3ce3f33833ce0ff3bf033
noncomputable def c2497trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c3c0f3ffcffff30c03ffcf33cfcff0f3ffcccf0f33f3cff3f3
noncomputable def c2497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65331) c2497trl c2497trr
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2497t⟩
theorem c2497tll_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tll.values = true := by
  decide +kernel
theorem c2497tlr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tlr.values = true := by
  decide +kernel
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c2497tll c2497tlr (by decide +kernel) c2497tll_closed c2497tlr_closed
theorem c2497trl_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497trl.values = true := by
  decide +kernel
theorem c2497trr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497trr.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65331) c2497trl c2497trr (by decide +kernel) c2497trl_closed c2497trr_closed
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 15256717207
noncomputable def c2498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc34f0d00c400d3037f00f303c000000c003c03fc0
noncomputable def c2498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff3cfff300fc033f0cccce3cc80f23f3bf33
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2498t⟩
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tl.values = true := by
  decide +kernel
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tr.values = true := by
  decide +kernel
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 1176733207
noncomputable def c2499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c8cce00c4000330033d
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2499t⟩
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499t.values = true := by
  decide +kernel
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 1176741207
noncomputable def c2500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccccef33bc32fcf4c32f03833d30f7c3d33c400000c7c31f3c4f3d
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2500t⟩
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500t.values = true := by
  decide +kernel
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 2456749207
noncomputable def c2501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fccef0cfcf2f0c8cf2333bf3d0cf4f3d30c4000c000031f0c4c32
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2501t⟩
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501t.values = true := by
  decide +kernel
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 15256749207
noncomputable def c2502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffccef0cfcf2f0c8cf2333bf3d0cf4f3d30f4000f000031f0f4c32
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2502t⟩
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  decide +kernel
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 5016773207
noncomputable def c2503tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800058a000a983562a7798130bd174e80000e0af3a000038200010688a04000013069500000000400000260d10000000008a056e98130bd1
noncomputable def c2503tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15604c1cdc05580004835ba6000289e7798000a2774ee002670af3b80099c2bce80026078002800982e2adc002670a7438000483
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008434120734) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26098340048000), (unpackWindows 10 3 5 0x2f3bba77bce8e9d2779add32adc02ac0028000), c2503t⟩
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tl.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tr.values = true := by
  decide +kernel
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008434120734) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 6296773207
noncomputable def c2504tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xacaa001eb2a55a8007aca000a001dc9805480f1ab24d64001eb2800000ee595000a00012280000002281000000004000001dcb1000000e588a040029dcb48a
noncomputable def c2504tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9600078bb2a6a001e51e55a800091fad6a000247c05480ee62fad640000e0d359000091f01520000e0eb29000038395640000e0eb2a800091f
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979230939850) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1dc772c0038000), (unpackWindows 8 3 5 0xad6b2ad6b2a95354d6402a40028000), c2504t⟩
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tl.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tr.values = true := by
  decide +kernel
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979230939850) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 11416773207
noncomputable def c2505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff23038c323cc8cf20cc403d00000c000c433d
noncomputable def c2505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf33338fcef0cfff3
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2505t⟩
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tl.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tr.values = true := by
  decide +kernel
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 12696773207
noncomputable def c2506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3338fce03c8cf23fc833d30c803100000c00cc4f32
noncomputable def c2506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c2506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2506tl c2506tr
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2506t⟩
theorem c2506tl_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506tl.values = true := by
  decide +kernel
theorem c2506tr_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506tr.values = true := by
  decide +kernel
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2506tl c2506tr (by decide +kernel) c2506tl_closed c2506tr_closed
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 24216773207
noncomputable def c2507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8f3233c833100000c000c433d
noncomputable def c2507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf33f3bc33fccfff3
noncomputable def c2507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2507tl c2507tr
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2507t⟩
theorem c2507tl_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tl.values = true := by
  decide +kernel
theorem c2507tr_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tr.values = true := by
  decide +kernel
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2507tl c2507tr (by decide +kernel) c2507tl_closed c2507tr_closed
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 25496773207
noncomputable def c2508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3338fce33c83f23fc833d30c803100000c00cc4f32
noncomputable def c2508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffffcfc3ffccfcf30fcff3f
noncomputable def c2508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2508tl c2508tr
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2508t⟩
theorem c2508tl_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tl.values = true := by
  decide +kernel
theorem c2508tr_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tr.values = true := by
  decide +kernel
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2508tl c2508tr (by decide +kernel) c2508tl_closed c2508tr_closed
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 1176781207
noncomputable def c2509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33f38f0e333bc333cc833d30c80f1000003100f4c0e
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2509t⟩
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  decide +kernel
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 2456789207
noncomputable def c2510tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc400313c0c7f031f0300ccc000003c00030303ccc0
noncomputable def c2510tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f2fccf43032fc0c8333d3ccc7f33100cf4f33d
noncomputable def c2510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c2510tll c2510tlr
noncomputable def c2510trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcce0c338f0cefc338fcf2fc3c80cf20f3cbfcf2
noncomputable def c2510trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30ffc03c330f3cc3ff0333f33bfcce3c0ccf00f
noncomputable def c2510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c2510trl c2510trr
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2510t⟩
theorem c2510tll_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510tll.values = true := by
  decide +kernel
theorem c2510tlr_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510tlr.values = true := by
  decide +kernel
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c2510tll c2510tlr (by decide +kernel) c2510tll_closed c2510tlr_closed
theorem c2510trl_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510trl.values = true := by
  decide +kernel
theorem c2510trr_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510trr.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c2510trl c2510trr (by decide +kernel) c2510trl_closed c2510trr_closed
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 15256789207
noncomputable def c2511tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33d0ccf4003100cc4f03dfc300fcc000003f0003c303fcc0
noncomputable def c2511tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f3ccfc3cce3c0ccf03f0f3c830ce0c0c830f2033c80cce
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c2511t⟩
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511tl.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511tr.values = true := by
  decide +kernel
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 2463045207
noncomputable def c2512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc7c310cc4f31c30003100030000300c31
noncomputable def c2512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f333bccef0c8cf2f3cbc33
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2512t⟩
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tl.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tr.values = true := by
  decide +kernel
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 3743045207
noncomputable def c2513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f333bc33003cc32000003103c4c0e
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2513t⟩
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  decide +kernel
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 8863045207
noncomputable def c2514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff30c3fc33fccfcf33cc8cce000003130c8fce
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2514t⟩
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  decide +kernel
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 10143045207
noncomputable def c2515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff30c3fc33fccfcf33cc8cce000003130c8fce
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2515t⟩
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  decide +kernel
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 15263053207
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc4c0d0cc4c31f0c4f31f3030c03303c0000030000300031
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffccef0cc33ff3cbc3233cbf0d0c34f0d30c8cce
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 15263061207
noncomputable def c2517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfccce30c8c0ef0cc0f10034cc00000c0000c430d
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2517t⟩
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  decide +kernel
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 15263069207
noncomputable def c2518tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf303f0c00f30330c000000f0000c300f0c0
noncomputable def c2518tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c34030dc0c34300dff3000031c00c7300d
noncomputable def c2518tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64704) c2518tlll c2518tllr
noncomputable def c2518tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3cbccf20f3cb0cf2f03c80cf2333cb00f20c0c800f2fcc34330dccc34f30d300c8c0f2
noncomputable def c2518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c2518tll c2518tlr
noncomputable def c2518trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf30333c0ccfcce0f33b3cceff338ccce0333b0cce0c33bfcf23033bc0cecc33bccce
noncomputable def c2518trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccff333f3ccffc33fc0cfcc33f0ccff303ffcccc303fcccccc333f0ccc33333cccc033f
noncomputable def c2518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c2518trl c2518trr
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2518t⟩
theorem c2518tlll_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tlll.values = true := by
  decide +kernel
theorem c2518tllr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tllr.values = true := by
  decide +kernel
theorem c2518tll_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64704) c2518tlll c2518tllr (by decide +kernel) c2518tlll_closed c2518tllr_closed
theorem c2518tlr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tlr.values = true := by
  decide +kernel
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c2518tll c2518tlr (by decide +kernel) c2518tll_closed c2518tlr_closed
theorem c2518trl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518trl.values = true := by
  decide +kernel
theorem c2518trr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518trr.values = true := by
  decide +kernel
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c2518trl c2518trr (by decide +kernel) c2518trl_closed c2518trr_closed
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 15263093207
noncomputable def c2519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc33ffcccfcef0cfcf33cc830d30c8fc00000cc000c4cce
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2519t⟩
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  decide +kernel
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 15263101207
noncomputable def c2520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc33ffcccfcef0cfcf33cc830d30c8fc00000cc000c4cce
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2520t⟩
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  decide +kernel
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 15263109207
noncomputable def c2521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf230c8f323c34c0d0c34032ff03cc03f03f000003c003300031
noncomputable def c2521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3fffcff33f3ccc3f0cccc33f0ccfce0338cce00ccf33
noncomputable def c2521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2521tl c2521tr
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2521t⟩
theorem c2521tl_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tl.values = true := by
  decide +kernel
theorem c2521tr_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tr.values = true := by
  decide +kernel
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2521tl c2521tr (by decide +kernel) c2521tl_closed c2521tr_closed
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 15263117207
noncomputable def c2522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc34f0d0037fc000c4c0df303f003303c000000c003c00fc0
noncomputable def c2522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc03ff3cfff330fc033f0cccce3cc80f23f3bf33
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2522t⟩
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tl.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tr.values = true := by
  decide +kernel
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 15263133207
noncomputable def c2523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcccef0cc33d0000cc000c4c32
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2523t⟩
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  decide +kernel
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c2524M : Machine 4 := unpackMachine4 15263141207
noncomputable def c2524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3df3c4c3df0f4031f0c4cc00003c00f300cf1
noncomputable def c2524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f333bcce30cbc32f03bc33
noncomputable def c2524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2524tl c2524tr
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2524t⟩
theorem c2524tl_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tl.values = true := by
  decide +kernel
theorem c2524tr_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tr.values = true := by
  decide +kernel
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2524tl c2524tr (by decide +kernel) c2524tl_closed c2524tr_closed
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 15263149207
noncomputable def c2525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7c3d0cf4f3df3000310003c003300c3d
noncomputable def c2525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f333bccef0c8cf2f3cbc33
noncomputable def c2525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2525tl c2525tr
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2525t⟩
theorem c2525tl_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tl.values = true := by
  decide +kernel
theorem c2525tr_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tr.values = true := by
  decide +kernel
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2525tl c2525tr (by decide +kernel) c2525tl_closed c2525tr_closed
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 15263157207
noncomputable def c2526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc323cc833d00c4c3d3cf7cc03f03f000003c003303fc0
noncomputable def c2526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cffff3f3ccff330fc333fcccfce33383cef0cccf3
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2526t⟩
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526tl.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526tr.values = true := by
  decide +kernel
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 15263181207
noncomputable def c2527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80f100f433d3300fc00000c003c00031
noncomputable def c2527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcf3ffcc03f3f3bc333038f0e333bf33
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2527t⟩
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tl.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tr.values = true := by
  decide +kernel
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 15263189207
noncomputable def c2528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf4c3200c4c3d0cf7cc03f03f000003c003303fc0
noncomputable def c2528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3ff3cfff330ffc330ccccce03c80ce3f3bf33
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2528t⟩
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tl.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tr.values = true := by
  decide +kernel
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 16543045207
noncomputable def c2529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ff33bc33f0ffc0e30cbc3233c400000c7c31f3c4cce
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2529t⟩
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  decide +kernel
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 21663045267
noncomputable def c2530tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3200c433130c8ccc00000c00330fcc
noncomputable def c2530tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33b30e033b00e33c8ff2003830e
noncomputable def c2530tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2530tll c2530tlr
noncomputable def c2530trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3333cccc33cf38fce00cfc33
noncomputable def c2530trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33fffccc3ff0fcf3f
noncomputable def c2530tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2530trl c2530trr
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2530t⟩
theorem c2530tll_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tll.values = true := by
  decide +kernel
theorem c2530tlr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tlr.values = true := by
  decide +kernel
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2530tll c2530tlr (by decide +kernel) c2530tll_closed c2530tlr_closed
theorem c2530trl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530trl.values = true := by
  decide +kernel
theorem c2530trr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530trr.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2530trl c2530trr (by decide +kernel) c2530trl_closed c2530trr_closed
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 21663045327
noncomputable def c2531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc833130c8f323330fcc00000c00c30031
noncomputable def c2531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcfff3cfff33f3bc33fccfc3f
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2531t⟩
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tl.values = true := by
  decide +kernel
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tr.values = true := by
  decide +kernel
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 21663045367
noncomputable def c2532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3830e3338cf23cc80f23fc8c3200c4331333000003000cc3f30332
noncomputable def c2532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cfcc3ff0fcf3f3fcccf3f3cc33300cfc33fccfff3
noncomputable def c2532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2532tl c2532tr
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2532t⟩
theorem c2532tl_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tl.values = true := by
  decide +kernel
theorem c2532tr_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tr.values = true := by
  decide +kernel
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2532tl c2532tr (by decide +kernel) c2532tl_closed c2532tr_closed
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 21663045387
noncomputable def c2533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8c323cc8cf23f3003100000c03330331
noncomputable def c2533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcfff3cfff33f3bc33fccfc3f
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2533t⟩
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tl.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tr.values = true := by
  decide +kernel
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 21663045467
noncomputable def c2534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0ef038f0e3fc8f3233c8c0e0cc4ffc00c40fc00000c033f0c32
noncomputable def c2534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cfcc3ff0fcf3fffcff33f3cffcef338fcef0cc03f
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2534t⟩
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tl.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tr.values = true := by
  decide +kernel
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 21663045487
noncomputable def c2535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8c323cc8cf23ff003100000c033f0331
noncomputable def c2535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcfff3cfff33f3bc33fccfc3f
noncomputable def c2535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2535tl c2535tr
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2535t⟩
theorem c2535tl_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535tl.values = true := by
  decide +kernel
theorem c2535tr_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535tr.values = true := by
  decide +kernel
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2535tl c2535tr (by decide +kernel) c2535tl_closed c2535tr_closed
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 21663045527
noncomputable def c2536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c80310cc4c3233f03fc00000c00f00ffc
noncomputable def c2536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f0cfff3ffccfcf33338fcef0cfff3
noncomputable def c2536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2536tl c2536tr
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2536t⟩
theorem c2536tl_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tl.values = true := by
  decide +kernel
theorem c2536tr_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tr.values = true := by
  decide +kernel
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2536tl c2536tr (by decide +kernel) c2536tl_closed c2536tr_closed
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 21663045567
noncomputable def c2537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcce0fc8ff203c8c323cc8cf200c43fc3ff00fc00000c033f0331
noncomputable def c2537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30ffcf3ffcc3333f3bc33fccfc3f
noncomputable def c2537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2537tl c2537tr
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2537t⟩
theorem c2537tl_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537tl.values = true := by
  decide +kernel
theorem c2537tr_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537tr.values = true := by
  decide +kernel
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2537tl c2537tr (by decide +kernel) c2537tl_closed c2537tr_closed
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 21663045587
noncomputable def c2538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc833130c8f3233f0ffc00000c00f00031
noncomputable def c2538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fffffc33ffcffcfff3cfff33f3bc33fccfc3f
noncomputable def c2538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2538tl c2538tr
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2538t⟩
theorem c2538tl_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tl.values = true := by
  decide +kernel
theorem c2538tr_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tr.values = true := by
  decide +kernel
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2538tl c2538tr (by decide +kernel) c2538tl_closed c2538tr_closed
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 22943045207
noncomputable def c2539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fffcc03ffcccfcef0cfcf33c38f3230380f1000003130c8cce
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2539t⟩
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  decide +kernel
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 1189445327
noncomputable def c2540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233fbc0c000000c3030031
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2540t⟩
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  decide +kernel
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 8869445387
noncomputable def c2541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303ccfe00cfc3300c4c32000000cf0300f2
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2541t⟩
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  decide +kernel
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 21669445387
noncomputable def c2542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc803130c80cc0003c0cfc33ccc
noncomputable def c2542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffcf330fc33333f8ffef0cff33
noncomputable def c2542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2542tl c2542tr
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2542t⟩
theorem c2542tl_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542tl.values = true := by
  decide +kernel
theorem c2542tr_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542tr.values = true := by
  decide +kernel
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2542tl c2542tr (by decide +kernel) c2542tl_closed c2542tr_closed
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 1189573427
noncomputable def c2543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3330c8c3df0f4cfef3f00fc33f0c3c0003c00f0f0031
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2543t⟩
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  decide +kernel
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 1189589427
noncomputable def c2544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3330c80fe33f803130f4c3c0003c00f0f3c3d
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2544t⟩
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  decide +kernel
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 6309445527
noncomputable def c2545tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4a94001eea94ab8007bd2000a0001228002ce2d48a000a001de9800280138bc00000008a040000271694000000004000004e2d100015e000267000045a2281
noncomputable def c2545tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9500135474a94000153d57b8000a1fbdee000287c054827153755e80000e0ef7a0000383bdee001ef48054800038352940000e0d4ab8000a1f
noncomputable def c2545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476260821970) c2545tl c2545tr
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2609c67168000), (unpackWindows 8 3 5 0xbdeeabdd4aba54a2a5402a40028000), c2545t⟩
theorem c2545tl_closed : every (GhostNGram.checkLocal c2545M c2545S 2) c2545tl.values = true := by
  decide +kernel
theorem c2545tr_closed : every (GhostNGram.checkLocal c2545M c2545S 2) c2545tr.values = true := by
  decide +kernel
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 2) c2545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476260821970) c2545tl c2545tr (by decide +kernel) c2545tl_closed c2545tr_closed
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 8869445527
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc43313ff3cfc0ff3ffc03f0f3cfcf0c3c00003c0f0f0cfc
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0ff3cfff3fc3cffef0ccff23cc8cf233fbf33
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 12709445527
noncomputable def c2547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf23cc80f20cc7ffc00c4c320ff0cfcf3f3c3c00003c0fcf0ffc
noncomputable def c2547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf3c3cc0ff03ff0fffcff33f3cc03333f8ffef0cc00f
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2547t⟩
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tl.values = true := by
  decide +kernel
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tr.values = true := by
  decide +kernel
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 15269445527
noncomputable def c2548tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff00ffc00ff033fc3cff030fc3c3f0f03c000000fc0fc0f3f0fc
noncomputable def c2548tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff0c3f8f0333c3fc30320cfc800313fff3fffc03cc43ff2
noncomputable def c2548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2548tl c2548tr
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2548t⟩
theorem c2548tl_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tl.values = true := by
  decide +kernel
theorem c2548tr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tr.values = true := by
  decide +kernel
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2548tl c2548tr (by decide +kernel) c2548tl_closed c2548tr_closed
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 17829445527
noncomputable def c2549tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28019bd44bda00017900548177dbc2a5e002eed0a97aeebbb4015375df6f00000337894016a000327000066f1100000000004000006e7110000017dce250002aefb9a4
noncomputable def c2549tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x54df737c701520cddf1ca9780196de000a001ea98a97aefb6ce01520000e0c002800048a000bb9c52280004e222814bdb75dd7b0000000228100017888a04002e6f148a
noncomputable def c2549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1303121458668) c2549tl c2549tr
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xbbec00c8337baee05defb9e6f1dce2bbac0058000), (unpackWindows 4 3 5 0x2a5e02a40028000), c2549t⟩
theorem c2549tl_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tl.values = true := by
  decide +kernel
theorem c2549tr_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tr.values = true := by
  decide +kernel
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1303121458668) c2549tl c2549tr (by decide +kernel) c2549tl_closed c2549tr_closed
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 19109445527
noncomputable def c2550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c0f0f3cfc
noncomputable def c2550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fccfe30c8cf23fcbcfe
noncomputable def c2550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2550tl c2550tr
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2550t⟩
theorem c2550tl_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550tl.values = true := by
  decide +kernel
theorem c2550tr_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550tr.values = true := by
  decide +kernel
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2550tl c2550tr (by decide +kernel) c2550tl_closed c2550tr_closed
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 21669445527
noncomputable def c2551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fccfe33c8ff2f0cc3313ff003133f00000f03c3c0ff0c32
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2551t⟩
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  decide +kernel
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 24229445527
noncomputable def c2552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c0f0f3cfc
noncomputable def c2552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fccfe30c8cf23fc8ffe
noncomputable def c2552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2552tl c2552tr
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2552t⟩
theorem c2552tl_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tl.values = true := by
  decide +kernel
theorem c2552tr_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tr.values = true := by
  decide +kernel
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2552tl c2552tr (by decide +kernel) c2552tl_closed c2552tr_closed
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 25509445527
noncomputable def c2553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc833130c8cf233f03fc00003c0f0f0031
noncomputable def c2553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33fbc330fcccff
noncomputable def c2553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2553tl c2553tr
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2553t⟩
theorem c2553tl_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tl.values = true := by
  decide +kernel
theorem c2553tr_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tr.values = true := by
  decide +kernel
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2553tl c2553tr (by decide +kernel) c2553tl_closed c2553tr_closed
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 1189493547
noncomputable def c2554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3103c7cfc0cf3f3cfff3fc000f3f000003c00f303c3c
noncomputable def c2554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3333f8ffefcccf3230f8fcd3c34ccd30c8f3e
noncomputable def c2554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2554tl c2554tr
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2554t⟩
theorem c2554tl_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554tl.values = true := by
  decide +kernel
theorem c2554tr_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554tr.values = true := by
  decide +kernel
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2554tl c2554tr (by decide +kernel) c2554tl_closed c2554tr_closed
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 1189501547
noncomputable def c2555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340310c37cfc0003c3cfcf3ffc
noncomputable def c2555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccffe30c8f3233fbc33
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2555t⟩
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tl.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tr.values = true := by
  decide +kernel
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 1189573547
noncomputable def c2556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffef0ccc3233f4ffd33fbffc00c7cfc0003c3c0ff03f1
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2556t⟩
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  decide +kernel
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 8869445587
noncomputable def c2557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32fff003130cbf3c0003c3c0cf3cfc
noncomputable def c2557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333ff3333f8ffef0cc0f3
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2557t⟩
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tl.values = true := by
  decide +kernel
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tr.values = true := by
  decide +kernel
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 21669445587
noncomputable def c2558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffccfef0cc3f300c4c320003c3c0ff03f2
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2558t⟩
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  decide +kernel
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 1192693547
noncomputable def c2559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc33fccccfe30c8f323ff80cdf037f0d3cf00000c00c3c00c7ccd
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2559t⟩
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  decide +kernel
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 1192773327
noncomputable def c2560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3dfcf4fcc000030c3330031
noncomputable def c2560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccffe30c8f3233fbc33
noncomputable def c2560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2560tl c2560tr
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2560t⟩
theorem c2560tl_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tl.values = true := by
  decide +kernel
theorem c2560tr_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tr.values = true := by
  decide +kernel
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2560tl c2560tr (by decide +kernel) c2560tl_closed c2560tr_closed
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 1192773367
noncomputable def c2561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4cf1f3c40310000cccf333c31
noncomputable def c2561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8f3ef0cbc3e0cfbf3e
noncomputable def c2561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2561tl c2561tr
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2561t⟩
theorem c2561tl_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tl.values = true := by
  decide +kernel
theorem c2561tr_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tr.values = true := by
  decide +kernel
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2561tl c2561tr (by decide +kernel) c2561tl_closed c2561tr_closed
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 1192773427
noncomputable def c2562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3330c8c3df0f4cfef3f00fc33f0c3c0003c00f0f0031
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2562t⟩
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  decide +kernel
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 1192781207
noncomputable def c2563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffef0ccc323ff7ffd33f8cfdf3f43f10000031f0f43fd
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2563t⟩
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  decide +kernel
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 8879045327
noncomputable def c2564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef0cc031000000c3030c32
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2564t⟩
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  decide +kernel
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 8879045387
noncomputable def c2565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33003cc320000c0c00c4cfe
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2565t⟩
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  decide +kernel
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 8879045527
noncomputable def c2566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c833130c8f323cf00fc00003c030f0031
noncomputable def c2566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf333f8ffef0cfff3
noncomputable def c2566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2566tl c2566tr
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2566t⟩
theorem c2566tl_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tl.values = true := by
  decide +kernel
theorem c2566tr_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tr.values = true := by
  decide +kernel
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2566tl c2566tr (by decide +kernel) c2566tl_closed c2566tr_closed
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 8879045587
noncomputable def c2567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33ff0f033fcf3f0cff33f03ccfe30c8f323cf00000c00c3c00c4ffe
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2567t⟩
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  decide +kernel
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 21679045327
noncomputable def c2568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c323cc8fcc000030c3330031
noncomputable def c2568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2568t⟩
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tl.values = true := by
  decide +kernel
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tr.values = true := by
  decide +kernel
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 21679045387
noncomputable def c2569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8c323cc8cf23f3003100000c03330331
noncomputable def c2569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcfff3cfff33ffbc33fccfc3f
noncomputable def c2569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2569tl c2569tr
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2569t⟩
theorem c2569tl_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569tl.values = true := by
  decide +kernel
theorem c2569tr_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569tr.values = true := by
  decide +kernel
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2569tl c2569tr (by decide +kernel) c2569tl_closed c2569tr_closed
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 21679045527
noncomputable def c2570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33f8cf23fcbc330cc4ffc00c4cfc00003c00ff0c32
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2570t⟩
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  decide +kernel
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 21679045587
noncomputable def c2571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0ccff233fbc3f30c80310cc4cfc00003c03ff0cf2
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2571t⟩
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  decide +kernel
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 1205445227
noncomputable def c2572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f83cc000000c0330031
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2572t⟩
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  decide +kernel
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 1205453247
noncomputable def c2573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f8031000000c0f300cd
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2573t⟩
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  decide +kernel
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 1205461247
noncomputable def c2574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f800d00003cc00c40cd
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2574t⟩
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  decide +kernel
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 1205493247
noncomputable def c2575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccfe3ffbf3330c80cd0f343cc000030000c4f32
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2575t⟩
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  decide +kernel
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 1205533247
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0fd30c8cfecf300310000c0c0f33031
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 1205541247
noncomputable def c2577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3f8c3203f70fdf0cbc3100c70313f300000f333ccff30c3d
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2577t⟩
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  decide +kernel
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 1205549247
noncomputable def c2578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3230f8cfe00c403d00000cc0f300fd
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2578t⟩
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  decide +kernel
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 1205581247
noncomputable def c2579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f83f100003cc00c40fd
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2579t⟩
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  decide +kernel
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 2485445267
noncomputable def c2580tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cc4ff3103cc40031c00c70f31c0f33c00c00f3303c00000003c0f0f03c3cc
noncomputable def c2580tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33c30330c3fb30fe3c0cff3f2003f833f2c00c83032ccfcb00fe
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2580t⟩
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tl.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tr.values = true := by
  decide +kernel
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 6325445267
noncomputable def c2581tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f2cc3c8f0f2f03cbff310c0c830f203cc7c3cc000c7c3c00000003c000f30ff31
noncomputable def c2581tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cffc03cf0cfcc03cf033f003cf00f300cf30fec00cf00fefcfc800fe0c3fbc033
noncomputable def c2581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2581tl c2581tr
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2581t⟩
theorem c2581tl_closed : every (GhostNGram.checkLocal c2581M c2581S 2) c2581tl.values = true := by
  decide +kernel
theorem c2581tr_closed : every (GhostNGram.checkLocal c2581M c2581S 2) c2581tr.values = true := by
  decide +kernel
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 2) c2581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2581tl c2581tr (by decide +kernel) c2581tl_closed c2581tr_closed
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 8885445267
noncomputable def c2582tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc33c00c0cc33330c30f03c3c00000003c0c0f00c00c
noncomputable def c2582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cc40f31c3cc4cf31f0f30003100f3303cc30f330031
noncomputable def c2582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c2582tll c2582tlr
noncomputable def c2582trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcbc0f20cfcb33f2c00c83032cfcc4ff31ffcc4c0f2
noncomputable def c2582trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf3c0cf300f3c33f30fe003fb00fe0c3f83033
noncomputable def c2582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c2582trl c2582trr
noncomputable def c2582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c2582tl c2582tr
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2582t⟩
theorem c2582tll_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582tll.values = true := by
  decide +kernel
theorem c2582tlr_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582tlr.values = true := by
  decide +kernel
theorem c2582tl_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c2582tll c2582tlr (by decide +kernel) c2582tll_closed c2582tlr_closed
theorem c2582trl_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582trl.values = true := by
  decide +kernel
theorem c2582trr_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582trr.values = true := by
  decide +kernel
theorem c2582tr_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c2582trl c2582trr (by decide +kernel) c2582trl_closed c2582trr_closed
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c2582tl c2582tr (by decide +kernel) c2582tl_closed c2582tr_closed
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 11445445267
noncomputable def c2583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30f8cf230c8f323fc83cc00c43c000000c00330331
noncomputable def c2583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0ff3cfff3fc3cffef0cccfe3cf80fe0ffbf33
noncomputable def c2583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2583tl c2583tr
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2583t⟩
theorem c2583tl_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tl.values = true := by
  decide +kernel
theorem c2583tr_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tr.values = true := by
  decide +kernel
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2583tl c2583tr (by decide +kernel) c2583tl_closed c2583tr_closed
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 12725445267
noncomputable def c2584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe0ff8ff203c8cf203f833130c83cc00003c000c4f32
noncomputable def c2584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3fff3003ff3300cfc33f3ccc0f
noncomputable def c2584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2584tl c2584tr
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2584t⟩
theorem c2584tl_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584tl.values = true := by
  decide +kernel
theorem c2584tr_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584tr.values = true := by
  decide +kernel
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2584tl c2584tr (by decide +kernel) c2584tl_closed c2584tr_closed
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 24245445267
noncomputable def c2585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fcffe33f83fef0ccff230c8cf200c40000f003cc0cc40fe
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2585t⟩
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  decide +kernel
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 25525445267
noncomputable def c2586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f8cf20fc8ff200c433100003c00f30c32
noncomputable def c2586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0ffbc330fcccff
noncomputable def c2586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2586tl c2586tr
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2586t⟩
theorem c2586tl_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tl.values = true := by
  decide +kernel
theorem c2586tr_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tr.values = true := by
  decide +kernel
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2586tl c2586tr (by decide +kernel) c2586tl_closed c2586tr_closed
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 2485445287
noncomputable def c2587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c7fcc00c70310f333cc00030000030fcc
noncomputable def c2587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33fc33303c0cf33fbcfef0c80f2c3c8033
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2587t⟩
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tl.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tr.values = true := by
  decide +kernel
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 6325445287
noncomputable def c2588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb03130c80f23f33fcc00003cccf30031
noncomputable def c2588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc0ff03c0cfc0cfc3333fbcfe00cc00f
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2588t⟩
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tl.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tr.values = true := by
  decide +kernel
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 8885445287
noncomputable def c2589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cff3cfc33fccfff333f8c323cc83cc000030000c4ffe
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2589t⟩
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  decide +kernel
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 11445445287
noncomputable def c2590tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c833100c83cc00003c00330031
noncomputable def c2590tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff80fe33f8c3e3cc8cf23fc8f3e
noncomputable def c2590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2590tll c2590tlr
noncomputable def c2590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf0f3ff0ff03c30f033fff3f3ccff3fcccc33f0ccf3333cc00f
noncomputable def c2590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2590tl c2590tr
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2590t⟩
theorem c2590tll_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tll.values = true := by
  decide +kernel
theorem c2590tlr_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tlr.values = true := by
  decide +kernel
theorem c2590tl_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2590tll c2590tlr (by decide +kernel) c2590tll_closed c2590tlr_closed
theorem c2590tr_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tr.values = true := by
  decide +kernel
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2590tl c2590tr (by decide +kernel) c2590tl_closed c2590tr_closed
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 12725445287
noncomputable def c2591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c8cfe3ff8c3200003cc00c4f32
noncomputable def c2591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f033fff30ccff33f3cc00f
noncomputable def c2591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2591tl c2591tr
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2591t⟩
theorem c2591tl_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tl.values = true := by
  decide +kernel
theorem c2591tr_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tr.values = true := by
  decide +kernel
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2591tl c2591tr (by decide +kernel) c2591tl_closed c2591tr_closed
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 17845445287
noncomputable def c2592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfef0cc03f00c4c3200000cc0f30c3e
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2592t⟩
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  decide +kernel
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 19125445287
noncomputable def c2593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fcc3200003cc00c4cfe
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2593t⟩
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  decide +kernel
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 22965445287
noncomputable def c2594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccfef0cc3f100003cc00c4c32
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2594t⟩
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  decide +kernel
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 24245445287
noncomputable def c2595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cf20fc8ff200c433100003c00f30c32
noncomputable def c2595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff3ffbc33f0fccff
noncomputable def c2595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2595tl c2595tr
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2595t⟩
theorem c2595tl_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595tl.values = true := by
  decide +kernel
theorem c2595tr_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595tr.values = true := by
  decide +kernel
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2595tl c2595tr (by decide +kernel) c2595tl_closed c2595tr_closed
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 25525445287
noncomputable def c2596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fcc0ff33fc3f233f803100003cc30cbc33
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2596t⟩
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  decide +kernel
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 1205445327
noncomputable def c2597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33ffbc33fcccc323cc83cc000030000c4cfe
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2597t⟩
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  decide +kernel
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 6325445347
noncomputable def c2598tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f2fc3c830f20c0cbc0f2cc3c80f313fcc7c3cc0000003cc000c7ff31
noncomputable def c2598tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33cf00ff003f300ffc03cc033f00cf30fefcfc830fec00ccf033
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2598t⟩
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tl.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tr.values = true := by
  decide +kernel
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 11445445347
noncomputable def c2599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8f3233c8ff200c433100000cc0f30c32
noncomputable def c2599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf333f8ffef0cfff3
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2599t⟩
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tl.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tr.values = true := by
  decide +kernel
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 12725445347
noncomputable def c2600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe3ff80f233c8ff20cc4c3200003cc00c4f32
noncomputable def c2600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c2600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2600tl c2600tr
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2600t⟩
theorem c2600tl_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tl.values = true := by
  decide +kernel
theorem c2600tr_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tr.values = true := by
  decide +kernel
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2600tl c2600tr (by decide +kernel) c2600tl_closed c2600tr_closed
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 24245445347
noncomputable def c2601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3333f8ffef0fcc3233c803100003cc0cc4ff2
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2601t⟩
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  decide +kernel
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 25525445347
noncomputable def c2602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf20fc833100003cc00c4c32
noncomputable def c2602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2602tl c2602tr
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2602t⟩
theorem c2602tl_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tl.values = true := by
  decide +kernel
theorem c2602tr_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tr.values = true := by
  decide +kernel
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2602tl c2602tr (by decide +kernel) c2602tl_closed c2602tr_closed
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 2485445367
noncomputable def c2603tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc330cccc03330c03330c00f03300000300003033c0
noncomputable def c2603tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc320cc4f31fcc403130c4fcc0f333ccff33c31
noncomputable def c2603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2603tll c2603tlr
noncomputable def c2603trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83fe3cfbf3e33f8ff2ffc8cf23ccbf32f3c833e
noncomputable def c2603trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0f33cfcf3fffbc33fcccff3
noncomputable def c2603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2603trl c2603trr
noncomputable def c2603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2603tl c2603tr
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2603t⟩
theorem c2603tll_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tll.values = true := by
  decide +kernel
theorem c2603tlr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tlr.values = true := by
  decide +kernel
theorem c2603tl_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2603tll c2603tlr (by decide +kernel) c2603tll_closed c2603tlr_closed
theorem c2603trl_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603trl.values = true := by
  decide +kernel
theorem c2603trr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603trr.values = true := by
  decide +kernel
theorem c2603tr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2603trl c2603trr (by decide +kernel) c2603trl_closed c2603trr_closed
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2603tl c2603tr (by decide +kernel) c2603tl_closed c2603tr_closed
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 6325445367
noncomputable def c2604tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x292b8009bd295ee0026f4800280098ae000b16c5628000262d89e95240026f480003622281000098b8e0800001317140000000040000045b110000000008a04002800058a
noncomputable def c2604tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5ca8002651c055a62d947bdee000289cab90131a37000e04c5aee5490000a27a4ae000289e57a00004830156000120e92a0000483bde8000120e57b8000a27
noncomputable def c2604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262967225298) c2604tl c2604tr
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x45b1026298b40048000), (unpackWindows 9 3 5 0x5ef795ef495d72a4a922ae402ac0028000), c2604t⟩
theorem c2604tl_closed : every (GhostNGram.checkLocal c2604M c2604S 2) c2604tl.values = true := by
  decide +kernel
theorem c2604tr_closed : every (GhostNGram.checkLocal c2604M c2604S 2) c2604tr.values = true := by
  decide +kernel
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 2) c2604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262967225298) c2604tl c2604tr (by decide +kernel) c2604tl_closed c2604tr_closed
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 8885445367
noncomputable def c2605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc83320cc4c323cc8f0c0f303c000000c03030031
noncomputable def c2605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f3fcfff3fc3ff3333ccffe33f83fef0cfcf3
noncomputable def c2605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2605tl c2605tr
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2605t⟩
theorem c2605tl_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tl.values = true := by
  decide +kernel
theorem c2605tr_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tr.values = true := by
  decide +kernel
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2605tl c2605tr (by decide +kernel) c2605tl_closed c2605tr_closed
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 11445445367
noncomputable def c2606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e3cf8cf20cc8f323fc80310cc40cc00003c00f30c32
noncomputable def c2606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfffcfc0ffc3ccf3f3cfc330ff8ffefcccff3
noncomputable def c2606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2606tl c2606tr
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2606t⟩
theorem c2606tl_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tl.values = true := by
  decide +kernel
theorem c2606tr_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tr.values = true := by
  decide +kernel
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2606tl c2606tr (by decide +kernel) c2606tl_closed c2606tr_closed
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 12725445367
noncomputable def c2607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8ffe3fc80f233c8cfe0cc833130c83cc00003c000c4f32
noncomputable def c2607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cf0f303fc0ffc3cff3ffcccf3f0cff33f3cc00f
noncomputable def c2607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2607tl c2607tr
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2607t⟩
theorem c2607tl_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tl.values = true := by
  decide +kernel
theorem c2607tr_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tr.values = true := by
  decide +kernel
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2607tl c2607tr (by decide +kernel) c2607tl_closed c2607tr_closed
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 17845445367
noncomputable def c2608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00000c00f00ccc
noncomputable def c2608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3c83320cc4c32f0c8f32
noncomputable def c2608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2608tll c2608tlr
noncomputable def c2608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffef3f83fe3ffbf3ef0f833e3cf8cfe
noncomputable def c2608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fcff3fccccf3f3cfff3
noncomputable def c2608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2608trl c2608trr
noncomputable def c2608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2608tl c2608tr
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2608t⟩
theorem c2608tll_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tll.values = true := by
  decide +kernel
theorem c2608tlr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tlr.values = true := by
  decide +kernel
theorem c2608tl_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2608tll c2608tlr (by decide +kernel) c2608tll_closed c2608tlr_closed
theorem c2608trl_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608trl.values = true := by
  decide +kernel
theorem c2608trr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608trr.values = true := by
  decide +kernel
theorem c2608tr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2608trl c2608trr (by decide +kernel) c2608trl_closed c2608trr_closed
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2608tl c2608tr (by decide +kernel) c2608tl_closed c2608tr_closed
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 19125445367
noncomputable def c2609tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f33ccc0f300cc00000c00f00ccc
noncomputable def c2609tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8cf23fc833200c433130c8f32
noncomputable def c2609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2609tll c2609tlr
noncomputable def c2609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffff3f3ccff3f0fff33fffbc330ffbf3e33fbcfe3ff8cf3
noncomputable def c2609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2609tl c2609tr
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2609t⟩
theorem c2609tll_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tll.values = true := by
  decide +kernel
theorem c2609tlr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tlr.values = true := by
  decide +kernel
theorem c2609tl_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2609tll c2609tlr (by decide +kernel) c2609tll_closed c2609tlr_closed
theorem c2609tr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tr.values = true := by
  decide +kernel
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2609tl c2609tr (by decide +kernel) c2609tl_closed c2609tr_closed
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 21685445367
noncomputable def c2610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc83320cc4c323cc83cc3f303c000000c03330031
noncomputable def c2610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f3fcfff3fcfff3333ccffe33f83fef0cfcf3
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2610t⟩
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tl.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tr.values = true := by
  decide +kernel
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 24245445367
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c833233c803100003c00f30331
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf30ff8ffef0ccff3
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 25525445367
noncomputable def c2612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff233f833233c83f200c433100003c00f30c32
noncomputable def c2612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3fcfc3ff0cccf30fcccff
noncomputable def c2612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2612tl c2612tr
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2612t⟩
theorem c2612tl_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612tl.values = true := by
  decide +kernel
theorem c2612tr_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612tr.values = true := by
  decide +kernel
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2612tl c2612tr (by decide +kernel) c2612tl_closed c2612tr_closed
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 2485445387
noncomputable def c2613tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333ccc03330cc3330c00f03300000300003033c0
noncomputable def c2613tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbf3130cbc32f0c4331ff3003130c4f31
noncomputable def c2613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2613tll c2613tlr
noncomputable def c2613trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfcfe3ffbffeffc80fe33cbcf23fc8cfe
noncomputable def c2613trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c30f3c3ff0fffccc0f3ccff33f3cfc0f
noncomputable def c2613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2613trl c2613trr
noncomputable def c2613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2613tl c2613tr
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2613t⟩
theorem c2613tll_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tll.values = true := by
  decide +kernel
theorem c2613tlr_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tlr.values = true := by
  decide +kernel
theorem c2613tl_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2613tll c2613tlr (by decide +kernel) c2613tll_closed c2613tlr_closed
theorem c2613trl_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613trl.values = true := by
  decide +kernel
theorem c2613trr_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613trr.values = true := by
  decide +kernel
theorem c2613tr_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2613trl c2613trr (by decide +kernel) c2613trl_closed c2613trr_closed
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2613tl c2613tr (by decide +kernel) c2613tl_closed c2613tr_closed
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 6325445387
noncomputable def c2614tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe98b6f480558000483a4ae0026f4a57b8009bd2bdee0026f48002800058a000a00262b8000000228100000000400000013171400011724e0af490009bd2
noncomputable def c2614tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7a01316bb3de8002651ef7b8000a27000e98ba89c07b8131a37bd24000289e92b8000a2795e8000120ef7a0000483000098b920e57b8000a27
noncomputable def c2614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828772836483) c2614tl c2614tr
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298b80048000), (unpackWindows 9 3 5 0x5ef795ef495c07b9ef4bd24001c0028000), c2614t⟩
theorem c2614tl_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614tl.values = true := by
  decide +kernel
theorem c2614tr_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614tr.values = true := by
  decide +kernel
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828772836483) c2614tl c2614tr (by decide +kernel) c2614tl_closed c2614tr_closed
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 8885445387
noncomputable def c2615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f3203c8031000000c0f30c32
noncomputable def c2615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3fff3303ff3300cfc330ccfcf3
noncomputable def c2615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2615tl c2615tr
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2615t⟩
theorem c2615tl_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tl.values = true := by
  decide +kernel
theorem c2615tr_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tr.values = true := by
  decide +kernel
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2615tl c2615tr (by decide +kernel) c2615tl_closed c2615tr_closed
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 11445445387
noncomputable def c2616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30f8cf23cc80f23fc80310cc40cc00000c00f30c32
noncomputable def c2616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cf0f303fc0ffc3ff33f3cfc3333f8ffe0ccfff3
noncomputable def c2616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2616tl c2616tr
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2616t⟩
theorem c2616tl_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tl.values = true := by
  decide +kernel
theorem c2616tr_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tr.values = true := by
  decide +kernel
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2616tl c2616tr (by decide +kernel) c2616tl_closed c2616tr_closed
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 12725445387
noncomputable def c2617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff80f233f8c3200003cc00c4f32
noncomputable def c2617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c00f303fcf3f0cc333fccfff3
noncomputable def c2617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2617tl c2617tr
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2617t⟩
theorem c2617tl_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tl.values = true := by
  decide +kernel
theorem c2617tr_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tr.values = true := by
  decide +kernel
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2617tl c2617tr (by decide +kernel) c2617tl_closed c2617tr_closed
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 16565445387
noncomputable def c2618t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc3f3f0c3fbf0fe3c0ccf3f10c0c8f3cc0000003cc000c40cf2
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0xf0c0), c2618t⟩
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 2) c2618t.values = true := by
  decide +kernel
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 17845445387
noncomputable def c2619tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbfcc00c43cc0000cccf330fcc
noncomputable def c2619tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8ff2ffc8cf23ccbf3203cbcf2
noncomputable def c2619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2619tll c2619tlr
noncomputable def c2619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33f30ffc3f3cffcf30ccff33fff8cfef3f8ffef0cfff3
noncomputable def c2619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2619tl c2619tr
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2619t⟩
theorem c2619tll_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tll.values = true := by
  decide +kernel
theorem c2619tlr_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tlr.values = true := by
  decide +kernel
theorem c2619tl_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2619tll c2619tlr (by decide +kernel) c2619tll_closed c2619tlr_closed
theorem c2619tr_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tr.values = true := by
  decide +kernel
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2619tl c2619tr (by decide +kernel) c2619tl_closed c2619tr_closed
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 19125445387
noncomputable def c2620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffccfc330ccfcf333f8f3203c803100003cc30c8ffe
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2620t⟩
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  decide +kernel
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 21685445387
noncomputable def c2621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffff330fff33f0cc333f3cccfe3cc80f200c400003303cc30c8ffe
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2621t⟩
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  decide +kernel
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 24245445387
noncomputable def c2622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe03c8cf23fc833130c83cc00003c000c4f32
noncomputable def c2622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f3cfff3ff3cfff3f0cc333fcccc3f
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2622t⟩
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tl.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tr.values = true := by
  decide +kernel
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 25525445387
noncomputable def c2623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3f233f8ffe30c8f3200003cc00c40f2
noncomputable def c2623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ffffccc3ffccfcf30fccf3f
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2623t⟩
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tl.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tr.values = true := by
  decide +kernel
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 1205453427
noncomputable def c2624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c0003000f000cfc
noncomputable def c2624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0c8cfef3fbc0d30c7c313034c32
noncomputable def c2624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2624tl c2624tr
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2624t⟩
theorem c2624tl_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tl.values = true := by
  decide +kernel
theorem c2624tr_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tr.values = true := by
  decide +kernel
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2624tl c2624tr (by decide +kernel) c2624tl_closed c2624tr_closed
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 1205461427
noncomputable def c2625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff0cfc0003c00f0f3cfc
noncomputable def c2625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc0d00c70313034c32
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2625t⟩
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tl.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tr.values = true := by
  decide +kernel
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 1205493427
noncomputable def c2626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f0cfcf3f003c0000c00f000c3c
noncomputable def c2626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330c8cfef3f8c0dfff00310037c0d
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2626t⟩
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tl.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tr.values = true := by
  decide +kernel
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 1205501427
noncomputable def c2627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbc0d0034c0d30cbffc0ff0ffc33f0000f003c3cf3f0031
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2627t⟩
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  decide +kernel
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 1205533427
noncomputable def c2628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333fbcfef0f403130f4c323ff3cfc0ff3c3c0003c0033f3ffc
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2628t⟩
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  decide +kernel
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 1205541427
noncomputable def c2629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc0003c00f0f3cfc
noncomputable def c2629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8c32f0c4c3df0f7c32
noncomputable def c2629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2629tl c2629tr
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2629t⟩
theorem c2629tl_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tl.values = true := by
  decide +kernel
theorem c2629tr_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tr.values = true := by
  decide +kernel
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2629tl c2629tr (by decide +kernel) c2629tl_closed c2629tr_closed
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 1205549427
noncomputable def c2630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3f8c3230f7c3df0cbffc0ff0ffc33f0000f003c3cf3f0031
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2630t⟩
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  decide +kernel
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 1205557427
noncomputable def c2631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333fbcfef0f403130f4c323ff3cfc0ff3c3c0003c0033f3ffc
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2631t⟩
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  decide +kernel
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 1205573427
noncomputable def c2632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c0003c0030f00fc
noncomputable def c2632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc3dfff003130f4c32
noncomputable def c2632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2632tl c2632tr
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2632t⟩
theorem c2632tl_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tl.values = true := by
  decide +kernel
theorem c2632tr_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tr.values = true := by
  decide +kernel
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2632tl c2632tr (by decide +kernel) c2632tl_closed c2632tr_closed
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 1205581427
noncomputable def c2633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130f4ffcfff003133f3cfc0003c00f0f03fc
noncomputable def c2633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0ccc3233fbcfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2633t⟩
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tl.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tr.values = true := by
  decide +kernel
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 1205589427
noncomputable def c2634t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0ccf03d0c0c830fe0c3f003fc00003f0003c0f00031
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2634t⟩
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634t.values = true := by
  decide +kernel
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 1205453447
noncomputable def c2635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3f8c323337ccdf0cb031fff0031cff0000c0f03fc3ff0c31
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2635t⟩
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  decide +kernel
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 1205461447
noncomputable def c2636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccccd30c8cfe00c703100003fccff300d
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2636t⟩
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  decide +kernel
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 1205493447
noncomputable def c2637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f3f03fc3ff0f3cfcf3c3c0000c3c0cf0cfc
noncomputable def c2637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0cfc32f0f8cfe3337ccd33c7cf1f034c32
noncomputable def c2637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2637tl c2637tr
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2637t⟩
theorem c2637tl_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tl.values = true := by
  decide +kernel
theorem c2637tr_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tr.values = true := by
  decide +kernel
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2637tl c2637tr (by decide +kernel) c2637tl_closed c2637tr_closed
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 1205501447
noncomputable def c2638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccfe3ffbf3330c8ccd3f3403100003fc0c34f32
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2638t⟩
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  decide +kernel
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 1205533447
noncomputable def c2639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0cbcfd30c8cfef0c7ffc00c43fc0003c3c3ff0cfd
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2639t⟩
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  decide +kernel
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 1205541447
noncomputable def c2640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0cbcfd30c8cfef0f4031f0c4ffc00003fcfff0cfd
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2640t⟩
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  decide +kernel
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 1205549447
noncomputable def c2641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbc32f3f4c32f0fbc3dfff00310ff000033f3cfc3ff0cfd
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2641t⟩
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  decide +kernel
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 1205573447
noncomputable def c2642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c8cfe00c40000ff0cfd
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2642t⟩
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  decide +kernel
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 1205581447
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0ccffd30c8cfe0fc4cfd00003fc00c43fd
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 1205445467
noncomputable def c2644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33fbc3300c40000ff0c32
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2644t⟩
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  decide +kernel
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 6325445487
noncomputable def c2645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb03130c80f23ff3ffc00003fccff0031
noncomputable def c2645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccfc0cfc3333fbcfe00cf00f
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2645t⟩
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tl.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tr.values = true := by
  decide +kernel
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 8885445487
noncomputable def c2646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc8cfe0cc4c3233c8f3c0ff0c3c00003c00cf0031
noncomputable def c2646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccff3ccff33ffbc3333cfff3
noncomputable def c2646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2646tl c2646tr
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2646t⟩
theorem c2646tl_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tl.values = true := by
  decide +kernel
theorem c2646tr_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tr.values = true := by
  decide +kernel
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2646tl c2646tr (by decide +kernel) c2646tl_closed c2646tr_closed
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 11445445487
noncomputable def c2647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf8f3e00f8cf23fc8c3e30c80310cc40fc00000c00ff0f32
noncomputable def c2647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3c3ff0ff33fff3303ff333ffbc33f3cfc0f
noncomputable def c2647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2647tl c2647tr
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2647t⟩
theorem c2647tl_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tl.values = true := by
  decide +kernel
theorem c2647tr_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tr.values = true := by
  decide +kernel
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2647tl c2647tr (by decide +kernel) c2647tl_closed c2647tr_closed
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 12725445487
noncomputable def c2648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c8cfe3ff8c3200003fc00c4f32
noncomputable def c2648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c3cf0f333c00ffccfcf3ffccc0f
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2648t⟩
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tl.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tr.values = true := by
  decide +kernel
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 15285445487
noncomputable def c2649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33fbcfef0cfffc00c43fc0003c3c3ff0c32
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2649t⟩
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  decide +kernel
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 17845445487
noncomputable def c2650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcfef0f8cfef0ccc32fff00310ff000033f3cfc3ff3c32
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2650t⟩
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  decide +kernel
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 19125445487
noncomputable def c2651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3fbc33f0fc03130c8ffc00003fcfff0cfe
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2651t⟩
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  decide +kernel
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 21685445487
noncomputable def c2652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff33fbc3300c40000ff0c32
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2652t⟩
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  decide +kernel
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 24245445487
noncomputable def c2653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c3233c803100003c00ff0331
noncomputable def c2653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2653t⟩
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tl.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tr.values = true := by
  decide +kernel
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 25525445487
noncomputable def c2654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3fffc330fcccff30c83f200003fc00c4cfe
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2654t⟩
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  decide +kernel
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 6325445527
noncomputable def c2655tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x150a8007aca856a001eb280029ded48a000a001de992a80007aca00000008a040003da2281000000004000001ded100000003bda50002800048a
noncomputable def c2655tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a54001e0fe15a800091fad6a000247c05480ef537ad640000e0d2a8000091f01520000e0d509000038385640000e0d50a800091f
noncomputable def c2655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979230939850) c2655tl c2655tr
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1de77b40038000), (unpackWindows 8 3 5 0xad6b0ad550aa5502a5402a40028000), c2655t⟩
theorem c2655tl_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tl.values = true := by
  decide +kernel
theorem c2655tr_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tr.values = true := by
  decide +kernel
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979230939850) c2655tl c2655tr (by decide +kernel) c2655tl_closed c2655tr_closed
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 8885445527
noncomputable def c2656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c80310cc4c323cf00fc00003c030f03fc
noncomputable def c2656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf333f8ffef0cfff3
noncomputable def c2656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2656tl c2656tr
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2656t⟩
theorem c2656tl_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tl.values = true := by
  decide +kernel
theorem c2656tr_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tr.values = true := by
  decide +kernel
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2656tl c2656tr (by decide +kernel) c2656tl_closed c2656tr_closed
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 11445445527
noncomputable def c2657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff230f8c323cc8cf20ff003100003c003f0331
noncomputable def c2657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf333f8ffef0cfff3
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2657t⟩
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tl.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tr.values = true := by
  decide +kernel
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 12725445527
noncomputable def c2658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe03c8cf23fc833130c83fc00003c000c4f32
noncomputable def c2658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c2658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2658tl c2658tr
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2658t⟩
theorem c2658tl_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658tl.values = true := by
  decide +kernel
theorem c2658tr_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658tr.values = true := by
  decide +kernel
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2658tl c2658tr (by decide +kernel) c2658tl_closed c2658tr_closed
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 15285445527
noncomputable def c2659tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc0fff033fc3cff3f3fc3c3f3f0fc000000fc0fc0f003fc
noncomputable def c2659tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc30fe3c0ccf0ff0c0c833f2ffff0003103cc43ff2
noncomputable def c2659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c2659tl c2659tr
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2659t⟩
theorem c2659tl_closed : every (GhostNGram.checkLocal c2659M c2659S 2) c2659tl.values = true := by
  decide +kernel
theorem c2659tr_closed : every (GhostNGram.checkLocal c2659M c2659S 2) c2659tr.values = true := by
  decide +kernel
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 2) c2659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c2659tl c2659tr (by decide +kernel) c2659tl_closed c2659tr_closed
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 17845445527
noncomputable def c2660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbffc00c4331f3f03fc00003c033f0ffc
noncomputable def c2660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcff33fbcfe33c8ff2f0fbffe
noncomputable def c2660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2660tl c2660tr
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2660t⟩
theorem c2660tl_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tl.values = true := by
  decide +kernel
theorem c2660tr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tr.values = true := by
  decide +kernel
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2660tl c2660tr (by decide +kernel) c2660tl_closed c2660tr_closed
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 19125445527
noncomputable def c2661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3ffcfe3fc8cfef0ccc3200c43313ff00000f003fcfff0cf2
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2661t⟩
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  decide +kernel
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 21685445527
noncomputable def c2662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33f8cf23fcbc330cc4ffc00c4cfc00003c00ff0c32
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2662t⟩
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662t.values = true := by
  decide +kernel
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 24245445527
noncomputable def c2663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0cccfe3ffbc3f33c833130c83fc00003c000c4ff2
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2663t⟩
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  decide +kernel
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 25525445527
noncomputable def c2664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8cf20fc803100003c00ff0331
noncomputable def c2664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2664t⟩
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tl.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tr.values = true := by
  decide +kernel
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 1205445547
noncomputable def c2665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfe3ff83f100003fc00c4c32
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2665t⟩
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  decide +kernel
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 2485445567
noncomputable def c2666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c320cc4c3230c7ffc00c7c31cff30fc0ff03c00003000c0f0ffc
noncomputable def c2666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fffef0ccccf0ff8cfef3f8ff2f3c83f2ffc8ffe
noncomputable def c2666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2666tl c2666tr
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2666t⟩
theorem c2666tl_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tl.values = true := by
  decide +kernel
theorem c2666tr_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tr.values = true := by
  decide +kernel
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2666tl c2666tr (by decide +kernel) c2666tl_closed c2666tr_closed
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 6325445567
noncomputable def c2667tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2000c700310c0c8c3fc0000003fcc0ff3c3fc
noncomputable def c2667tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff2c3fc8cff2f3fcbf0f20c3cb30f23c3c80ff2
noncomputable def c2667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c2667tll c2667tlr
noncomputable def c2667trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000f300cfc0333c0cf30fe3ffcbfff20c3f80033
noncomputable def c2667trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3fc0cf3c03ff00f3033c33cf
noncomputable def c2667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c2667trl c2667trr
noncomputable def c2667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c2667tl c2667tr
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2667t⟩
theorem c2667tll_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667tll.values = true := by
  decide +kernel
theorem c2667tlr_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667tlr.values = true := by
  decide +kernel
theorem c2667tl_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c2667tll c2667tlr (by decide +kernel) c2667tll_closed c2667tlr_closed
theorem c2667trl_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667trl.values = true := by
  decide +kernel
theorem c2667trr_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667trr.values = true := by
  decide +kernel
theorem c2667tr_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c2667trl c2667trr (by decide +kernel) c2667trl_closed c2667trr_closed
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c2667tl c2667tr (by decide +kernel) c2667tl_closed c2667tr_closed
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 8885445567
noncomputable def c2668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f230c8f3203c83fc000003c0cf0031
noncomputable def c2668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333fcf33ffbc33fccfff3
noncomputable def c2668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2668tl c2668tr
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2668t⟩
theorem c2668tl_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tl.values = true := by
  decide +kernel
theorem c2668tr_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tr.values = true := by
  decide +kernel
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2668tl c2668tr (by decide +kernel) c2668tl_closed c2668tr_closed
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 11445445567
noncomputable def c2669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0cf83f23cc8cf23fc80310cc40fc00000c00ff0c32
noncomputable def c2669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fcf3ffcfc3333f8ffefccfc0f
noncomputable def c2669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2669tl c2669tr
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2669t⟩
theorem c2669tl_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tl.values = true := by
  decide +kernel
theorem c2669tr_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tr.values = true := by
  decide +kernel
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2669tl c2669tr (by decide +kernel) c2669tl_closed c2669tr_closed
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 12725445567
noncomputable def c2670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3f233f8ffe30c8f3200003fc00c40f2
noncomputable def c2670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c3cf0f333c00ffccfcf3ffccc0f
noncomputable def c2670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2670tl c2670tr
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2670t⟩
theorem c2670tl_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tl.values = true := by
  decide +kernel
theorem c2670tr_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tr.values = true := by
  decide +kernel
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2670tl c2670tr (by decide +kernel) c2670tl_closed c2670tr_closed
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 15285445567
noncomputable def c2671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffe0fc8cfef0cfffc00c7cfc0003c3c0ff0c32
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2671t⟩
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  decide +kernel
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 17845445567
noncomputable def c2672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf20fc8c3200c4331f0c83fc3ff0cfc00003c0f3f3ffc
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfef0f8cfe0ffbc33
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2672t⟩
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tl.values = true := by
  decide +kernel
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 19125445567
noncomputable def c2673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc833130c8cf23ff3ffc00003c00ff0031
noncomputable def c2673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc33f3f83fe3ffbc3f
noncomputable def c2673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2673tl c2673tr
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2673t⟩
theorem c2673tl_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tl.values = true := by
  decide +kernel
theorem c2673tr_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tr.values = true := by
  decide +kernel
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2673tl c2673tr (by decide +kernel) c2673tl_closed c2673tr_closed
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 21685445567
noncomputable def c2674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fbc3333fcc3200003fc00c43f2
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2674t⟩
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  decide +kernel
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 24245445567
noncomputable def c2675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8cf20fc803100003c00ff0331
noncomputable def c2675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c2675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2675tl c2675tr
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2675t⟩
theorem c2675tl_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tl.values = true := by
  decide +kernel
theorem c2675tr_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tr.values = true := by
  decide +kernel
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2675tl c2675tr (by decide +kernel) c2675tl_closed c2675tr_closed
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 25525445567
noncomputable def c2676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3fffc330fcccff30c83f200003fc00c4cfe
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2676t⟩
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  decide +kernel
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 2485445587
noncomputable def c2677tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcc3f03fccff303c00030000f000fc
noncomputable def c2677tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbc3233c833100c4c31f0c4c32
noncomputable def c2677tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2677tll c2677tlr
noncomputable def c2677trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccffe33fbcfe0ffbffe
noncomputable def c2677trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf3fcfff3f03fccf
noncomputable def c2677tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2677trl c2677trr
noncomputable def c2677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2677tl c2677tr
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2677t⟩
theorem c2677tll_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tll.values = true := by
  decide +kernel
theorem c2677tlr_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tlr.values = true := by
  decide +kernel
theorem c2677tl_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2677tll c2677tlr (by decide +kernel) c2677tll_closed c2677tlr_closed
theorem c2677trl_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677trl.values = true := by
  decide +kernel
theorem c2677trr_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677trr.values = true := by
  decide +kernel
theorem c2677tr_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2677trl c2677trr (by decide +kernel) c2677trl_closed c2677trr_closed
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2677tl c2677tr (by decide +kernel) c2677tl_closed c2677tr_closed
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 6325445587
noncomputable def c2678tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f7b8009bd20156000120e8c90009bd264ae0026f4a57b8009bd2000117a4e08002800058a00000000400000013179400000008a0400280098ae
noncomputable def c2678tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d18002651ef7b8000a27000e98be89c07a013163fa324000289d92b8000a2795e8000120ef7a0000483000098bd20e57b8000a27
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1729261208707) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298bc0048000), (unpackWindows 9 3 5 0x5ef795eec95c07a51923d18001c0028000), c2678t⟩
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tl.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tr.values = true := by
  decide +kernel
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1729261208707) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 8885445587
noncomputable def c2679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f320fc8031000033c0ff0c32
noncomputable def c2679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fff3333fcf3f0cff3303cc3f3
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2679t⟩
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tl.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tr.values = true := by
  decide +kernel
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 11445445587
noncomputable def c2680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0cf83f23cc8cf23fc80310cc40fc00000c00ff0c32
noncomputable def c2680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33fcf30fcfc3333f8ffefccfff3
noncomputable def c2680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2680tl c2680tr
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2680t⟩
theorem c2680tl_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tl.values = true := by
  decide +kernel
theorem c2680tr_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tr.values = true := by
  decide +kernel
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2680tl c2680tr (by decide +kernel) c2680tl_closed c2680tr_closed
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 12725445587
noncomputable def c2681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3f233f8ffe30c8f3200003fc00c40f2
noncomputable def c2681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccfffcc00ffccfcf30fccc0f
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2681t⟩
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tl.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tr.values = true := by
  decide +kernel
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 15285445587
noncomputable def c2682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffc330fc8cfe0fcfffc00c7cfc0003c3c0ff0c32
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2682t⟩
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  decide +kernel
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 17845445587
noncomputable def c2683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8c320fc8ffc0000cfc0ff0031
noncomputable def c2683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffc33f3f8ffefff83f3
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2683t⟩
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tl.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tr.values = true := by
  decide +kernel
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 19125445587
noncomputable def c2684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c320fcbffc00003fc3ff0031
noncomputable def c2684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2684tl c2684tr
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2684t⟩
theorem c2684tl_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tl.values = true := by
  decide +kernel
theorem c2684tr_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tr.values = true := by
  decide +kernel
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2684tl c2684tr (by decide +kernel) c2684tl_closed c2684tr_closed
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 21685445587
noncomputable def c2685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc330fcccff30c83f200003fc00c4cfe
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2685t⟩
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685t.values = true := by
  decide +kernel
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 24245445587
noncomputable def c2686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8cf20fc803100003c00ff0331
noncomputable def c2686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc3f30ff8ffef0cfc3f
noncomputable def c2686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2686tl c2686tr
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2686t⟩
theorem c2686tl_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tl.values = true := by
  decide +kernel
theorem c2686tr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tr.values = true := by
  decide +kernel
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2686tl c2686tr (by decide +kernel) c2686tl_closed c2686tr_closed
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 25525445587
noncomputable def c2687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3fffc330fcccff30c83f200003fc00c4cfe
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2687t⟩
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  decide +kernel
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 1208653227
noncomputable def c2688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f8031000000c03303cd
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2688t⟩
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  decide +kernel
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 1208653247
noncomputable def c2689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f800d00000cc00c43cd
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2689t⟩
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689t.values = true := by
  decide +kernel
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 1208653267
noncomputable def c2690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfe30ccc3e30c803e03f83cd0fc40cd00c400000300cc03c4032
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2690t⟩
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690t.values = true := by
  decide +kernel
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 1208653327
noncomputable def c2691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccfe3ffbf3330c80310f340cc00003000f30f32
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2691t⟩
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  decide +kernel
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 1208653427
noncomputable def c2692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4031c0c4c3130f00fc0003000f0030fc
noncomputable def c2692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3233fbcfe3f37fcdf0343cdcf34c32
noncomputable def c2692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2692tl c2692tr
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2692t⟩
theorem c2692tl_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tl.values = true := by
  decide +kernel
theorem c2692tr_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tr.values = true := by
  decide +kernel
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2692tl c2692tr (by decide +kernel) c2692tl_closed c2692tr_closed
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 1208653447
noncomputable def c2693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc0c4c31f0c70fc000300003f0031
noncomputable def c2693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8c32cf34fcdff37c32
noncomputable def c2693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2693tl c2693tr
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2693t⟩
theorem c2693tl_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tl.values = true := by
  decide +kernel
theorem c2693tr_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tr.values = true := by
  decide +kernel
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2693tl c2693tr (by decide +kernel) c2693tl_closed c2693tr_closed
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 1208653467
noncomputable def c2694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3230f8cfe00c40cd000003c03f03cd
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2694t⟩
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  decide +kernel
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 1208661207
noncomputable def c2695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f80cd000003100343cd
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2695t⟩
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695t.values = true := by
  decide +kernel
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 8888677207
noncomputable def c2696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cff3cfc33fccfff333f8c323cc803100003000f34ffe
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2696t⟩
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  decide +kernel
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 1208693207
noncomputable def c2697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33ffbc33fcccc323cc803100003000f34cfe
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2697t⟩
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  decide +kernel
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 15288717207
noncomputable def c2698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd30c8c0d00c400d3c37f00f303c000000c003c03fc0
noncomputable def c2698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff3cfff300ffc330cccffe03c8cfe00cff33
noncomputable def c2698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2698tl c2698tr
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2698t⟩
theorem c2698tl_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tl.values = true := by
  decide +kernel
theorem c2698tr_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tr.values = true := by
  decide +kernel
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2698tl c2698tr (by decide +kernel) c2698tl_closed c2698tr_closed
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 1208733227
noncomputable def c2699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf3fd30c8cfe00c7031000300c33303fd
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2699t⟩
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699t.values = true := by
  decide +kernel
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 1208733247
noncomputable def c2700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbc330ff73fd30cb03100f4ccc0000c0000c703d
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2700t⟩
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700t.values = true := by
  decide +kernel
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c2701M : Machine 4 := unpackMachine4 1208733267
noncomputable def c2701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd3fc43f1cfc7ff133c4031c0c4ccc0003c0cf333cf1
noncomputable def c2701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cccfe03fb0fef3f8c32c0fbffdcff4ffdc0cbc3e
noncomputable def c2701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2701tl c2701tr
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2701t⟩
theorem c2701tl_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tl.values = true := by
  decide +kernel
theorem c2701tr_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tr.values = true := by
  decide +kernel
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2701tl c2701tr (by decide +kernel) c2701tl_closed c2701tr_closed
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 1208733327
noncomputable def c2702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccfe3ffbf3330c80310ff4ccc000030c3f30f32
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2702t⟩
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702t.values = true := by
  decide +kernel
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 1208733447
noncomputable def c2703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3330c8ffdfff4cfef0f403130f4cfc0003c00f3f03fd
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2703t⟩
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703t.values = true := by
  decide +kernel
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 1208733467
noncomputable def c2704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbc32fff4c32f0f83fd33f7cfdf3f0000f0f0cfc00c4ffd
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2704t⟩
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704t.values = true := by
  decide +kernel
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 1208741207
noncomputable def c2705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0cbffd30c8cfe0ff4cfdf3f7c310000031f0f4ffd
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2705t⟩
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705t.values = true := by
  decide +kernel
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 6328773207
noncomputable def c2706tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x190a8007aca856a001eb280029deb48a000a001de992c80007aca0000f588a0400000ef595000000004000001deb10000000008a04002800048a
noncomputable def c2706tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a58001e0fe15a800091fad6a000247c05480ef62fad640000e0d2c8000091f01520000e0d909000038385640000e0d90a800091f
noncomputable def c2706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979230939850) c2706tl c2706tr
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1de77ac0038000), (unpackWindows 8 3 5 0xad6b0ad590aa5902a5802a40028000), c2706t⟩
theorem c2706tl_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706tl.values = true := by
  decide +kernel
theorem c2706tr_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706tr.values = true := by
  decide +kernel
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979230939850) c2706tl c2706tr (by decide +kernel) c2706tl_closed c2706tr_closed
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 11448773207
noncomputable def c2707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff230f8c323cc8cf20cc40fd00003c000c43fd
noncomputable def c2707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf333f8ffef0cfff3
noncomputable def c2707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2707tl c2707tr
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2707t⟩
theorem c2707tl_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tl.values = true := by
  decide +kernel
theorem c2707tr_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tr.values = true := by
  decide +kernel
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2707tl c2707tr (by decide +kernel) c2707tl_closed c2707tr_closed
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 12728773207
noncomputable def c2708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe03c8cf23fc83fd30c803100003c00cc4f32
noncomputable def c2708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c2708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2708tl c2708tr
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2708t⟩
theorem c2708tl_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tl.values = true := by
  decide +kernel
theorem c2708tr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tr.values = true := by
  decide +kernel
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2708tl c2708tr (by decide +kernel) c2708tl_closed c2708tr_closed
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 24248773207
noncomputable def c2709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0cccfe3ffbc3f33c83fd30c803100003c00cc4ff2
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2709t⟩
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709t.values = true := by
  decide +kernel
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 25528773207
noncomputable def c2710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8cf20fc833100003c000c43fd
noncomputable def c2710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2710tl c2710tr
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2710t⟩
theorem c2710tl_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tl.values = true := by
  decide +kernel
theorem c2710tr_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tr.values = true := by
  decide +kernel
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2710tl c2710tr (by decide +kernel) c2710tl_closed c2710tr_closed
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 3771893207
noncomputable def c2711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb30dc3373cd00c400d0000c003c0300d
noncomputable def c2711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fcf3ffccccf3ffbc330fc8cfe0ffbf33
noncomputable def c2711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2711tl c2711tr
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2711t⟩
theorem c2711tl_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tl.values = true := by
  decide +kernel
theorem c2711tr_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tr.values = true := by
  decide +kernel
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2711tl c2711tr (by decide +kernel) c2711tl_closed c2711tr_closed
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 8891845327
noncomputable def c2712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccffcccffef0cfcf333f8f320fc8031000030c30c83fe
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2712t⟩
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712t.values = true := by
  decide +kernel
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 8891845347
noncomputable def c2713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccffcccffef0cfcf333f8f320fc8031000030c30c83fe
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2713t⟩
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  decide +kernel
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 8891845387
noncomputable def c2714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff80f20fc8cfe00c4c32000000c0c30f32
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333fcf300cfc33fccfff3
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2714t⟩
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 8891845527
noncomputable def c2715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf20fc8c3200c43313cc833c3cf03c000000c030f00fc
noncomputable def c2715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33ff33f3ccffe33f83fef0cfff3
noncomputable def c2715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2715tl c2715tr
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2715t⟩
theorem c2715tl_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tl.values = true := by
  decide +kernel
theorem c2715tr_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tr.values = true := by
  decide +kernel
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2715tl c2715tr (by decide +kernel) c2715tl_closed c2715tr_closed
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 8891845547
noncomputable def c2716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e3cc83f230f80f1000033c00c4c32
noncomputable def c2716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333fc3333f83fe3ffbf33
noncomputable def c2716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2716tl c2716tr
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2716t⟩
theorem c2716tl_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tl.values = true := by
  decide +kernel
theorem c2716tr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tr.values = true := by
  decide +kernel
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2716tl c2716tr (by decide +kernel) c2716tl_closed c2716tr_closed
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 8891845587
noncomputable def c2717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fff3333c0f3f0cff33f3cc3fe0fc8cfe30c80000cf00313cc8ffe
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2717t⟩
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  decide +kernel
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 10171893207
noncomputable def c2718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccffcccffef0cfcf333f8f320fc830d000003130c83fe
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2718t⟩
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  decide +kernel
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 15291845227
noncomputable def c2719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8c31f0c4031cf33fccc0c7ccc03330ccc030000c00000cf0303cc
noncomputable def c2719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0ccffefff8cff0ff8cfef3f8ff20fcb3f2ffcb3fe
noncomputable def c2719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2719tl c2719tr
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2719t⟩
theorem c2719tl_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tl.values = true := by
  decide +kernel
theorem c2719tr_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tr.values = true := by
  decide +kernel
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2719tl c2719tr (by decide +kernel) c2719tl_closed c2719tr_closed
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 15291845327
noncomputable def c2720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbcccff30031f030f0c000000c3033f0c
noncomputable def c2720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffcf3ffcccff3ffbc330fc8cfe0ffbf33
noncomputable def c2720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2720tl c2720tr
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2720t⟩
theorem c2720tl_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tl.values = true := by
  decide +kernel
theorem c2720tr_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tr.values = true := by
  decide +kernel
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2720tl c2720tr (by decide +kernel) c2720tl_closed c2720tr_closed
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 15291845367
noncomputable def c2721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8c323cc83f2f333fcc0003c0cfc30031
noncomputable def c2721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffcf3ffcccff3ffbc3303f8cfe0ffbf33
noncomputable def c2721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2721tl c2721tr
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2721t⟩
theorem c2721tl_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tl.values = true := by
  decide +kernel
theorem c2721tr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tr.values = true := by
  decide +kernel
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2721tl c2721tr (by decide +kernel) c2721tl_closed c2721tr_closed
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 15291845467
noncomputable def c2722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c32f0cbffc0003c3cf3f0031
noncomputable def c2722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fcffe33fbcfe0ffbffe
noncomputable def c2722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2722tl c2722tr
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2722t⟩
theorem c2722tl_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722tl.values = true := by
  decide +kernel
theorem c2722tr_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722tr.values = true := by
  decide +kernel
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2722tl c2722tr (by decide +kernel) c2722tl_closed c2722tr_closed
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 15291845527
noncomputable def c2723tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fffc000c43ffcfcff00ffc3fff3f0fc0cff3f03c000000fc03c3f0f3fc
noncomputable def c2723tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffcffff3c3fc33ff3cffc30fe00ff80ff20c0c833f20ffc8f033
noncomputable def c2723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c2723tl c2723tr
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2723t⟩
theorem c2723tl_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723tl.values = true := by
  decide +kernel
theorem c2723tr_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723tr.values = true := by
  decide +kernel
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c2723tl c2723tr (by decide +kernel) c2723tl_closed c2723tr_closed
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 15291845567
noncomputable def c2724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffe33f83fef0cc03130cbcfc0003c3cfff03f2
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2724t⟩
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  decide +kernel
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 15291845587
noncomputable def c2725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff33f83fef0cc03130cbcfc0003c3cfff03f2
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2725t⟩
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  decide +kernel
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 21691845327
noncomputable def c2726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffff333fff333ffbc33f3cccfe3cc83f200c40000c003cc30c83fe
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2726t⟩
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  decide +kernel
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 21691845387
noncomputable def c2727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff80f20fc8cfe00c4c3200000cc0f30f32
noncomputable def c2727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33ffcf3f0cc333fccfff3
noncomputable def c2727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2727tl c2727tr
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2727t⟩
theorem c2727tl_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tl.values = true := by
  decide +kernel
theorem c2727tr_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tr.values = true := by
  decide +kernel
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2727tl c2727tr (by decide +kernel) c2727tl_closed c2727tr_closed
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 21691845527
noncomputable def c2728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf200c433130c83fc00003c033f0ffc
noncomputable def c2728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc333fc8cfe0ffbc3f
noncomputable def c2728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2728tl c2728tr
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2728t⟩
theorem c2728tl_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tl.values = true := by
  decide +kernel
theorem c2728tr_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tr.values = true := by
  decide +kernel
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2728tl c2728tr (by decide +kernel) c2728tl_closed c2728tr_closed
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 21691845547
noncomputable def c2729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff8ffef0ccc320fc803100003fc0fc4cfe
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2729t⟩
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729t.values = true := by
  decide +kernel
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 21691845587
noncomputable def c2730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fef0cc3f330c83f200003fc00c4cfe
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2730t⟩
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730t.values = true := by
  decide +kernel
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 22971893207
noncomputable def c2731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffff333fff333ffbc33f3cccfe3cc83f20f340000c0003130c83fe
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2731t⟩
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  decide +kernel
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 2495045327
noncomputable def c2732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc3cffcccffef0cfcf33cc803130c80cc00003000f30cfe
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2732t⟩
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  decide +kernel
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 3775093207
noncomputable def c2733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc3cffcccffef0cfcf33cc83cd30c803100003000334cfe
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2733t⟩
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733t.values = true := by
  decide +kernel
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 8895045207
noncomputable def c2734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc3cff0cff33f3ccf3233f8031000030030c8ffe
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2734t⟩
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734t.values = true := by
  decide +kernel
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 15295045227
noncomputable def c2735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffccfef0cc3ff00c7031000300c3330c32
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2735t⟩
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  decide +kernel
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 15295045267
noncomputable def c2736tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032ff30031c0c7ccc0003c0c3330fcc
noncomputable def c2736tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f80fec3fbff20fcb3f23fcb03e
noncomputable def c2736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2736tll c2736tlr
noncomputable def c2736trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cccf3f3cfffe0ffb3fe3ff8c33
noncomputable def c2736trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff3fcfff333fc3ff
noncomputable def c2736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2736trl c2736trr
noncomputable def c2736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2736tl c2736tr
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2736t⟩
theorem c2736tll_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tll.values = true := by
  decide +kernel
theorem c2736tlr_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tlr.values = true := by
  decide +kernel
theorem c2736tl_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2736tll c2736tlr (by decide +kernel) c2736tll_closed c2736tlr_closed
theorem c2736trl_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736trl.values = true := by
  decide +kernel
theorem c2736trr_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736trr.values = true := by
  decide +kernel
theorem c2736tr_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2736trl c2736trr (by decide +kernel) c2736trl_closed c2736trr_closed
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2736tl c2736tr (by decide +kernel) c2736tl_closed c2736tr_closed
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 15295045327
noncomputable def c2737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc3fffcccffef0cfcf33cc803130c8ccc000030c3f30cfe
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2737t⟩
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737t.values = true := by
  decide +kernel
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 15295045367
noncomputable def c2738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc803e30cbfcc00c4f32f333f0c3333c0c0000c0c3c30fcc
noncomputable def c2738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0fff3cfff333ffc33fccccfe0cf8f3e3ff80f3
noncomputable def c2738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2738tl c2738tr
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2738t⟩
theorem c2738tl_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tl.values = true := by
  decide +kernel
theorem c2738tr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tr.values = true := by
  decide +kernel
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2738tl c2738tr (by decide +kernel) c2738tl_closed c2738tr_closed
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 15295045467
noncomputable def c2739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff3fbc33f3ffc3e30cbc32f3f0000f0f0cfc00c4cfe
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2739t⟩
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739t.values = true := by
  decide +kernel
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 15295045527
noncomputable def c2740tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff03ffc0cff0f3fcfcff0f0fcfc3f3f03c000000fc00c3f003fc
noncomputable def c2740tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff3c0ccf0ff00ffc33f20ffc80f31ffff000310c0c830fe
noncomputable def c2740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c2740tl c2740tr
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2740t⟩
theorem c2740tl_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740tl.values = true := by
  decide +kernel
theorem c2740tr_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740tr.values = true := by
  decide +kernel
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c2740tl c2740tr (by decide +kernel) c2740tl_closed c2740tr_closed
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 15295045567
noncomputable def c2741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbffc00c7cfc0003c3c33f0ffc
noncomputable def c2741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffc3333f83fe3ff83f3
noncomputable def c2741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2741tl c2741tr
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2741t⟩
theorem c2741tl_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tl.values = true := by
  decide +kernel
theorem c2741tr_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tr.values = true := by
  decide +kernel
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2741tl c2741tr (by decide +kernel) c2741tl_closed c2741tr_closed
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 15295045587
noncomputable def c2742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff33fbc3300c400033f0c32
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2742t⟩
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742t.values = true := by
  decide +kernel
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 21695045227
noncomputable def c2743tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4de2281836003cf1b000000022816c3079bd541b0c0007a4c2c3079bd54005800f3c6c6c1a79ee0900029e7b8242c1a79ee0900001e6f1000000000040314b000010086280002c70b0c0007a4c
noncomputable def c2743tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20d480f3dbf862803cdedc05480f3dbfa3520000e0db069e6f4aa01520000e0c00000f3797c51a001e6980029e6f48a000a001e698002800048a016137a9b860d84dea6e1c51a0001228b069e6f4aa
noncomputable def c2743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2304786835161) c2743tl c2743tr
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e679bc0038000), (unpackWindows 10 3 5 0x1b0c1618862906c0058628d6c1a58340028000), c2743t⟩
theorem c2743tl_closed : every (GhostNGram.checkLocal c2743M c2743S 2) c2743tl.values = true := by
  decide +kernel
theorem c2743tr_closed : every (GhostNGram.checkLocal c2743M c2743S 2) c2743tr.values = true := by
  decide +kernel
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 2) c2743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2304786835161) c2743tl c2743tr (by decide +kernel) c2743tl_closed c2743tr_closed
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 21695045267
noncomputable def c2744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e03f83f230c8cf23fc8fcc00c4ccc00003c00f30331
noncomputable def c2744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffccf30fcf3fe33f83fef0ccff3
noncomputable def c2744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2744tl c2744tr
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2744t⟩
theorem c2744tl_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tl.values = true := by
  decide +kernel
theorem c2744tr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tr.values = true := by
  decide +kernel
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2744tl c2744tr (by decide +kernel) c2744tl_closed c2744tr_closed
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 21695045327
noncomputable def c2745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc833130c8f323330fcc00003c00c30031
noncomputable def c2745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3ff3fc3fff3cfff33ffbc33fccfc3f
noncomputable def c2745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2745tl c2745tr
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2745t⟩
theorem c2745tl_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tl.values = true := by
  decide +kernel
theorem c2745tr_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tr.values = true := by
  decide +kernel
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2745tl c2745tr (by decide +kernel) c2745tl_closed c2745tr_closed
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 21695045367
noncomputable def c2746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff833e33f83f23cc8cf23fc8c3200c43310f300000f00ccc3f30332
noncomputable def c2746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3ffcffcff3fcfcf30fcc0f3f0cff3333cfff3
noncomputable def c2746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2746tl c2746tr
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2746t⟩
theorem c2746tl_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tl.values = true := by
  decide +kernel
theorem c2746tr_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tr.values = true := by
  decide +kernel
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2746tl c2746tr (by decide +kernel) c2746tl_closed c2746tr_closed
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 21695045387
noncomputable def c2747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc833130c8f323330fcc00000c00f00031
noncomputable def c2747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fffffc33ffcffcfff3cfff33ffbc33fccfc3f
noncomputable def c2747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2747tl c2747tr
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2747t⟩
theorem c2747tl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tl.values = true := by
  decide +kernel
theorem c2747tr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tr.values = true := by
  decide +kernel
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2747tl c2747tr (by decide +kernel) c2747tl_closed c2747tr_closed
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 21695045467
noncomputable def c2748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2f0f833130c8cf20ff0ffc00003c033f0031
noncomputable def c2748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cfc3ff3f8ffefff8cff
noncomputable def c2748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2748tl c2748tr
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2748t⟩
theorem c2748tl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tl.values = true := by
  decide +kernel
theorem c2748tr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tr.values = true := by
  decide +kernel
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2748tl c2748tr (by decide +kernel) c2748tl_closed c2748tr_closed
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 21695045487
noncomputable def c2749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0ccff233fbc3f30c80310cc4cfc00003c03ff0cf2
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2749t⟩
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  decide +kernel
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 21695045527
noncomputable def c2750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0fffc333fc8cfef0fcc3200c43310ff00000f00cfc3ff0cf2
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2750t⟩
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  decide +kernel
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 21695045567
noncomputable def c2751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc833130c8cf20ff0ffc00003c033f0031
noncomputable def c2751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f33f83fef0cccff
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2751t⟩
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tl.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tr.values = true := by
  decide +kernel
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 21695045587
noncomputable def c2752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0ccff233fbc3f30c80310cc4cfc00003c03ff0cf2
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2752t⟩
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  decide +kernel
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 22975045207
noncomputable def c2753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffef0ccc3200000310fc4cfe
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2753t⟩
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  decide +kernel
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 2498309327
noncomputable def c2754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccf30c8c33f0cc031003400c0000c00c030032
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2754t⟩
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  decide +kernel
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 2498309427
noncomputable def c2755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0cfc33cc33c0c8c32f0cf00dc0c400dc0f0000300003c00c4032
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2755t⟩
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  decide +kernel
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 2498389427
noncomputable def c2756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4c31f0c403dc0f003100030003003031
noncomputable def c2756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccf33cbcf2f0c80f2c3cbc33
noncomputable def c2756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2756tl c2756tr
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2756t⟩
theorem c2756tl_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tl.values = true := by
  decide +kernel
theorem c2756tr_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tr.values = true := by
  decide +kernel
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2756tl c2756tr (by decide +kernel) c2756tl_closed c2756tr_closed
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 3778277207
noncomputable def c2757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3cd30c8033003700d0000031c0c40cd
noncomputable def c2757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033cccf0f3cff3c3cc3f3cfcc00f
noncomputable def c2757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2757tl c2757tr
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2757t⟩
theorem c2757tl_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tl.values = true := by
  decide +kernel
theorem c2757tr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tr.values = true := by
  decide +kernel
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2757tl c2757tr (by decide +kernel) c2757tl_closed c2757tr_closed
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 3778293207
noncomputable def c2758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc32f0cc00d0000c0000c700d
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2758t⟩
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  decide +kernel
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 3807173207
noncomputable def c2759tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b48037c7e5015bc7f3f45bf6f1fcfd1866c0003694000037c795016c0003695b480000cc900000008a04002801be58a432006f960ada6f8fe40000000004000006f8f100fb69be3f90000071e2281
noncomputable def c2759tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1bf6837ca3f000a0026cdc056837ca3f2b68004a0bc0568000483a4320026c7feda001282ffb7fbe3dbc9b45800096e2b7fbe3dbc8002800068afb68006d7c690c8000382000bbe3da2a1938000483
noncomputable def c2759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745713808881) c2759tl c2759tr
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x6f8006f7c78000), (unpackWindows 10 3 5 0x3edf95bfa433f6d0ada36906fda02b40028000), c2759t⟩
theorem c2759tl_closed : every (GhostNGram.checkLocal c2759M c2759S 2) c2759tl.values = true := by
  decide +kernel
theorem c2759tr_closed : every (GhostNGram.checkLocal c2759M c2759S 2) c2759tr.values = true := by
  decide +kernel
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 2) c2759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745713808881) c2759tl c2759tr (by decide +kernel) c2759tl_closed c2759tr_closed
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 5077493207
noncomputable def c2760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00ef0cc00d0000c0000c4c32
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2760t⟩
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  decide +kernel
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 5077509207
noncomputable def c2761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccfc038c33f0cc03230c80310000c00003400e
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2761t⟩
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  decide +kernel
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 5077589207
noncomputable def c2762tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf40c310f0c400310cc00f3000c0c403000f000fc003c000000030000300033000c300
noncomputable def c2762tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00ec0038c00e3ccc8c3320ccc800f20f0c8f032330c8c032030f43c3d0c0c8fc32
noncomputable def c2762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2762tll c2762tlr
noncomputable def c2762trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccccfc33ff0cff033cc0ccf033cf0ccc0ce0033b00ce30c38cc0ef303b030ef0c3bc0ce
noncomputable def c2762trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3cf30f3c33cf0f33cf0cf3333cfccf3033c300f0f03cf0f3fcccf30f3fc3cc30cf
noncomputable def c2762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c2762trl c2762trr
noncomputable def c2762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199694) c2762tl c2762tr
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c2762t⟩
theorem c2762tll_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tll.values = true := by
  decide +kernel
theorem c2762tlr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tlr.values = true := by
  decide +kernel
theorem c2762tl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2762tll c2762tlr (by decide +kernel) c2762tll_closed c2762tlr_closed
theorem c2762trl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trl.values = true := by
  decide +kernel
theorem c2762trr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trr.values = true := by
  decide +kernel
theorem c2762tr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c2762trl c2762trr (by decide +kernel) c2762trl_closed c2762trr_closed
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199694) c2762tl c2762tr (by decide +kernel) c2762tl_closed c2762tr_closed
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 5093493207
noncomputable def c2763t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c3032300f8f033000c4000d000003000cc000c00d
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2763t⟩
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 2) c2763t.values = true := by
  decide +kernel
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 5093517207
noncomputable def c2764tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf8c00d0c0c80031000003000cc000000d
noncomputable def c2764tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c0ff30033c00f3000cc30333c0cc03f3
noncomputable def c2764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c2764tl c2764tr
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2764t⟩
theorem c2764tl_closed : every (GhostNGram.checkLocal c2764M c2764S 2) c2764tl.values = true := by
  decide +kernel
theorem c2764tr_closed : every (GhostNGram.checkLocal c2764M c2764S 2) c2764tr.values = true := by
  decide +kernel
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 2) c2764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c2764tl c2764tr (by decide +kernel) c2764tl_closed c2764tr_closed
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 5093573207
noncomputable def c2765tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xba5801468e0a960051a38625801468e0000468b10000000000400ae9800010063a600004000028051a38
noncomputable def c2765tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000122805700028cd4b1c000a3352c48a34bb100014588a040000a34595015228d2ec53748a34bb1
noncomputable def c2765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c2765tll c2765tlr
noncomputable def c2765trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xba6e0145348a9b80514d2626e01453492c7000099eba580001228002c68b48a015c0002678a9600514d2
noncomputable def c2765trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4dd2000991c0548a3462f4b12000991d89600077274b120000e0c00280077272a58001dc9ee960007727
noncomputable def c2765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796931) c2765trl c2765trr
noncomputable def c2765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1689532761226) c2765tl c2765tr
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xa3400a31a2c0010000), (unpackWindows 13 3 5 0x5d37626e54dd2c700aeba58c4b0a9626e94b1202a40028000), c2765t⟩
theorem c2765tll_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765tll.values = true := by
  decide +kernel
theorem c2765tlr_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765tlr.values = true := by
  decide +kernel
theorem c2765tl_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c2765tll c2765tlr (by decide +kernel) c2765tll_closed c2765tlr_closed
theorem c2765trl_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765trl.values = true := by
  decide +kernel
theorem c2765trr_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765trr.values = true := by
  decide +kernel
theorem c2765tr_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796931) c2765trl c2765trr (by decide +kernel) c2765trl_closed c2765trr_closed
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1689532761226) c2765tl c2765tr (by decide +kernel) c2765tl_closed c2765tr_closed
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 5093589207
noncomputable def c2766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb03230c80f2c0c403d0000c0000c703d
noncomputable def c2766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff0ccc0f00fb03e30cfc0f
noncomputable def c2766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2766tl c2766tr
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2766t⟩
theorem c2766tl_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tl.values = true := by
  decide +kernel
theorem c2766tr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tr.values = true := by
  decide +kernel
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2766tl c2766tr (by decide +kernel) c2766tl_closed c2766tr_closed
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 5109493207
noncomputable def c2767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8c323cc80310000cc03f0030d
noncomputable def c2767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fff3333ff33c3fb3fef0cfcf3
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2767t⟩
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tl.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tr.values = true := by
  decide +kernel
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 5109509207
noncomputable def c2768tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16ad8a0400056d5b4000000008a064b90015b40000000004000028015b402ae40056d032b90015b40
noncomputable def c2768tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1600002a9800056cc382000a000162a4b9000038201560adb32572582b6cc95e560adb3272b90000382
noncomputable def c2768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2844181) c2768tll c2768tlr
noncomputable def c2768trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x156000120c002d6d55da5c8e000120e4bc80155da00200adaaf8ab900155da2af2005576b2bc80155da
noncomputable def c2768trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1560ada55d72580009575e56000255c002800982f92e4002607f2b9000981f00015b3e07c00382b67b3
noncomputable def c2768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736855365663) c2768trl c2768trr
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1591285385894) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x56d5b5400a8000), (unpackWindows 11 3 5 0x195e64bc9579cae525c8ab92f2b5c9602ac0028000), c2768t⟩
theorem c2768tll_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tll.values = true := by
  decide +kernel
theorem c2768tlr_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tlr.values = true := by
  decide +kernel
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2844181) c2768tll c2768tlr (by decide +kernel) c2768tll_closed c2768tlr_closed
theorem c2768trl_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768trl.values = true := by
  decide +kernel
theorem c2768trr_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768trr.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736855365663) c2768trl c2768trr (by decide +kernel) c2768trl_closed c2768trr_closed
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1591285385894) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 5109573207
noncomputable def c2769tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32b90000382000a000162979582b6cc900000ad9a556e582b6cc972e40000e0b2b90015b4000000008a040028015b400000000040000056cd10072e40056d0000059a2281
noncomputable def c2769tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16e580009575e56000255c002800982f72e4002607f2b9000981f01560ad9cdf2bc80155da5c8e000120cab700155da01600002a997280000aa672f200557680558000483
noncomputable def c2769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762107274) c2769tl c2769tr
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x56c0056b668000), (unpackWindows 10 3 5 0x32bcb979cae4e5c8ab72f2b5b9602ac0028000), c2769t⟩
theorem c2769tl_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769tl.values = true := by
  decide +kernel
theorem c2769tr_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769tr.values = true := by
  decide +kernel
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762107274) c2769tl c2769tr (by decide +kernel) c2769tl_closed c2769tr_closed
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 5109589207
noncomputable def c2770tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf331000c43331cccc430c000000c0c0f030330c0
noncomputable def c2770tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f20c0c8c0f2f03c8c03200cf4c33df0cf7c032
noncomputable def c2770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c2770tll c2770tlr
noncomputable def c2770trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf033c00f8c03ecc0ccfcf2033c83cf2cf3cbfcf2
noncomputable def c2770trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33fc0cf0c33ff30ffc03c330f3cc3cc0cf
noncomputable def c2770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c2770trl c2770trr
noncomputable def c2770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2770tl c2770tr
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2770t⟩
theorem c2770tll_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770tll.values = true := by
  decide +kernel
theorem c2770tlr_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770tlr.values = true := by
  decide +kernel
theorem c2770tl_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c2770tll c2770tlr (by decide +kernel) c2770tll_closed c2770tlr_closed
theorem c2770trl_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770trl.values = true := by
  decide +kernel
theorem c2770trr_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770trr.values = true := by
  decide +kernel
theorem c2770tr_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c2770trl c2770trr (by decide +kernel) c2770trl_closed c2770trr_closed
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2770tl c2770tr (by decide +kernel) c2770tl_closed c2770tr_closed
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 8898245227
noncomputable def c2771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c430c3c33f0cc300c0c00030000303c0c
noncomputable def c2771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf2f0cfc0f30cbc320cc4f31fcc4cf2
noncomputable def c2771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2771tl c2771tr
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2771t⟩
theorem c2771tl_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771tl.values = true := by
  decide +kernel
theorem c2771tr_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771tr.values = true := by
  decide +kernel
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2771tl c2771tr (by decide +kernel) c2771tl_closed c2771tr_closed
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 8901445247
noncomputable def c2772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31fc30031c0c730c00030000c30f0c
noncomputable def c2772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fc3203c70f130c8c0e
noncomputable def c2772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2772tl c2772tr
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2772t⟩
theorem c2772tl_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772tl.values = true := by
  decide +kernel
theorem c2772tr_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772tr.values = true := by
  decide +kernel
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2772tl c2772tr (by decide +kernel) c2772tl_closed c2772tr_closed
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 8904645247
noncomputable def c2773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc32303bc3300c7031000030ccc300f1
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2773t⟩
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  decide +kernel
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 8917445247
noncomputable def c2774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30c8c0ef0cc031000000c0c300f1
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2774t⟩
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  decide +kernel
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 8923845247
noncomputable def c2775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303830e30c8f3200380f10fc430c000030000c4032
noncomputable def c2775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcf3ffcc0cff0ccf333338fce30cff33
noncomputable def c2775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2775tl c2775tr
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2775t⟩
theorem c2775tl_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tl.values = true := by
  decide +kernel
theorem c2775tr_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tr.values = true := by
  decide +kernel
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2775tl c2775tr (by decide +kernel) c2775tl_closed c2775tr_closed
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 8927045247
noncomputable def c2776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf303bc33003c0f1000030c00c4c32
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2776t⟩
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  decide +kernel
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 8936645247
noncomputable def c2777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333fc32c3c4c3230fbc3100c70313c300000c3330cfc300f1
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2777t⟩
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  decide +kernel
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 8939845247
noncomputable def c2778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff0ccccff0cb0f130c8c3ec0c7f0c00c730c000030c3c300f1
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2778t⟩
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778t.values = true := by
  decide +kernel
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 8943045247
noncomputable def c2779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc3ef0cc0f1000030c00c4c32
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2779t⟩
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  decide +kernel
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 8955845247
noncomputable def c2780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc3e03fbc3303c4c32000030c00c43f2
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2780t⟩
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  decide +kernel
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 8959045247
noncomputable def c2781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf8c323cc8c3e00c40f100003000c303f1
noncomputable def c2781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3fcf33ffbc33fccfff3
noncomputable def c2781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2781tl c2781tr
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2781t⟩
theorem c2781tl_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tl.values = true := by
  decide +kernel
theorem c2781tr_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tr.values = true := by
  decide +kernel
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2781tl c2781tr (by decide +kernel) c2781tl_closed c2781tr_closed
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 8898245267
noncomputable def c2782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8c330cc8f3203c803100c800c00003000c30c32
noncomputable def c2782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3c3c0cf333cff3ffcccf33ccff33f3ccc0f
noncomputable def c2782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2782tl c2782tr
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2782t⟩
theorem c2782tl_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tl.values = true := by
  decide +kernel
theorem c2782tr_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tr.values = true := by
  decide +kernel
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2782tl c2782tr (by decide +kernel) c2782tl_closed c2782tr_closed
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 8898245287
noncomputable def c2783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f30fccc32000030c00c7c33
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2783t⟩
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  decide +kernel
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 8898245327
noncomputable def c2784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff33f3cfff330c8f32000030c00c7c33
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2784t⟩
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  decide +kernel
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 8898245347
noncomputable def c2785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff33f3cfff330c8f32000030c00c7c33
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2785t⟩
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  decide +kernel
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 8898245367
noncomputable def c2786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0cf333fcf33ccff33ffccc3330c8f3200c40000c0030c00cbc33
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2786t⟩
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  decide +kernel
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 8898245387
noncomputable def c2787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcc0f3f3cfff3f0ccf3200cc031000030c30cbf33
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2787t⟩
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  decide +kernel
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 8898309427
noncomputable def c2788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c430d00c8fc00000300330033c
noncomputable def c2788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffcc0cf333ff3330cfc333ccfcf3
noncomputable def c2788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2788tl c2788tr
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2788t⟩
theorem c2788tl_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788tl.values = true := by
  decide +kernel
theorem c2788tr_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788tr.values = true := by
  decide +kernel
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2788tl c2788tr (by decide +kernel) c2788tl_closed c2788tr_closed
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 8898389427
noncomputable def c2789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf433c00c403d3300fc00000c003c0003c
noncomputable def c2789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccffccfcf33cc80f2f0cfff3
noncomputable def c2789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2789tl c2789tr
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2789t⟩
theorem c2789tl_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tl.values = true := by
  decide +kernel
theorem c2789tr_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tr.values = true := by
  decide +kernel
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2789tl c2789tr (by decide +kernel) c2789tl_closed c2789tr_closed
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 8901445447
noncomputable def c2790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333fc32f3c4c32f03bc3100c4c313cf0000c00033cfcf0cf1
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2790t⟩
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  decide +kernel
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 8904645447
noncomputable def c2791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff03bcf130cbc33c0c7f3c00c733c000033c3cf0cf1
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2791t⟩
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  decide +kernel
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 8917445447
noncomputable def c2792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333fc32f3c4c32f03bc31fcf00310cf000030f3c3c3cf0cf1
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2792t⟩
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  decide +kernel
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 8923845447
noncomputable def c2793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0e30c8f320038cf13fc433c000030000c4032
noncomputable def c2793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcff3cfff3033fc333ccffcefc3bcce30cff33
noncomputable def c2793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2793tl c2793tr
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2793t⟩
theorem c2793tl_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tl.values = true := by
  decide +kernel
theorem c2793tr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tr.values = true := by
  decide +kernel
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2793tl c2793tr (by decide +kernel) c2793tl_closed c2793tr_closed
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 8927045447
noncomputable def c2794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7f3c00c4c31f0f033c000003c30f0f3c
noncomputable def c2794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333fc0ef3c4c32f0cbc33
noncomputable def c2794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2794tl c2794tr
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2794t⟩
theorem c2794tl_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tl.values = true := by
  decide +kernel
theorem c2794tr_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tr.values = true := by
  decide +kernel
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2794tl c2794tr (by decide +kernel) c2794tl_closed c2794tr_closed
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 8936645447
noncomputable def c2795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff0f8c32f0cbc3333c4031f0c4f3c000033cfcf3cf1
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2795t⟩
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  decide +kernel
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 8939845447
noncomputable def c2796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc3e30cbc32f0cc03133c4f3c000033cfcf3cf1
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2796t⟩
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  decide +kernel
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 8943045447
noncomputable def c2797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cbc3ef0cc03133c4f3c000033cfcf3cf1
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2797t⟩
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  decide +kernel
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 8955845447
noncomputable def c2798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fc33333cffef3f83fefffbc3e30c83f233c40000cf00313fc4cfe
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2798t⟩
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  decide +kernel
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 8959045447
noncomputable def c2799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3ef0cccf1000033c00c4c32
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2799t⟩
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  decide +kernel
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 8898245467
noncomputable def c2800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccff3cbc3233cbc3300c4f3cfcf3c3c0000c3c0cf0c32
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2800t⟩
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  decide +kernel
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 8898245487
noncomputable def c2801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf3fcccf3f3cfff3f0ccc323cc833c000030000c7f33
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2801t⟩
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  decide +kernel
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 8898245527
noncomputable def c2802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc80fc00c433130f033c00000c00f00f3c
noncomputable def c2802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff33fcbc33fccfc0f
noncomputable def c2802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2802tl c2802tr
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2802t⟩
theorem c2802tl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tl.values = true := by
  decide +kernel
theorem c2802tr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tr.values = true := by
  decide +kernel
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2802tl c2802tr (by decide +kernel) c2802tl_closed c2802tr_closed
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 8904645547
noncomputable def c2803tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf1cf3c4c0f1f03c40cf1f0cf0003100000033c30cf0c031
noncomputable def c2803tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33ff30e3c0cc30cfcc038330eff3c43032cc0c8f30e
noncomputable def c2803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c2803tl c2803tr
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2803t⟩
theorem c2803tl_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803tl.values = true := by
  decide +kernel
theorem c2803tr_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803tr.values = true := by
  decide +kernel
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c2803tl c2803tr (by decide +kernel) c2803tl_closed c2803tr_closed
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 8911045547
noncomputable def c2804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033f0ccf323038f0e00c40f100003000cf0c32
noncomputable def c2804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fff3333c3cff3cf3f3fccf0f333ccff3
noncomputable def c2804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2804tl c2804tr
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2804t⟩
theorem c2804tl_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tl.values = true := by
  decide +kernel
theorem c2804tr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tr.values = true := by
  decide +kernel
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2804tl c2804tr (by decide +kernel) c2804tl_closed c2804tr_closed
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 8917445547
noncomputable def c2805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccffcccf0ef0cfcf33cc80f130c833c000003c00c4c0e
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2805t⟩
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  decide +kernel
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 8923845547
noncomputable def c2806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038c323cc800e00c40f100003000cf0032
noncomputable def c2806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffcc0cf333ff3330cfc333ccfcf3
noncomputable def c2806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2806tl c2806tr
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2806t⟩
theorem c2806tl_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tl.values = true := by
  decide +kernel
theorem c2806tr_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tr.values = true := by
  decide +kernel
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2806tl c2806tr (by decide +kernel) c2806tl_closed c2806tr_closed
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 8927045547
noncomputable def c2807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf003cccff3cfc33fccfff33038c323cc8031000033c03c4f0e
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2807t⟩
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  decide +kernel
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 8943045547
noncomputable def c2808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff330f8c323cc8031000033c03c4f3e
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2808t⟩
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  decide +kernel
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 8949445547
noncomputable def c2809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3203c43f130c83fc000033c03f0031
noncomputable def c2809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333fc333cf8cfe3ffbf33
noncomputable def c2809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2809tl c2809tr
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2809t⟩
theorem c2809tl_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tl.values = true := by
  decide +kernel
theorem c2809tr_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tr.values = true := by
  decide +kernel
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2809tl c2809tr (by decide +kernel) c2809tl_closed c2809tr_closed
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 8955845547
noncomputable def c2810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fff3333ff3303fbc33f3ccc3e3cc83f203c40000cf003130c8f3e
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2810t⟩
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  decide +kernel
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 8959045547
noncomputable def c2811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0cf333fcf3f0cff33ffccc3e30c8f3200c40000c0033c03c4f3e
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2811t⟩
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811t.values = true := by
  decide +kernel
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 8898245567
noncomputable def c2812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3c3cccfffcff33f3ccc0f03c8c323cc833c000003c00c7c33
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2812t⟩
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  decide +kernel
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 8898245587
noncomputable def c2813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f303cfcf3ffccf32f0cc031000033c30cbf33
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2813t⟩
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  decide +kernel
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 10181461207
noncomputable def c2814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30df0c40f1c3c7031000300000c4c31
noncomputable def c2814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fc323c37f0d30c8c0e
noncomputable def c2814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2814tl c2814tr
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2814t⟩
theorem c2814tl_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814tl.values = true := by
  decide +kernel
theorem c2814tr_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814tr.values = true := by
  decide +kernel
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2814tl c2814tr (by decide +kernel) c2814tl_closed c2814tr_closed
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 10213461207
noncomputable def c2815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccccfcc34c3230f80f130340310003c00c0c430d
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2815t⟩
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  decide +kernel
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 10178293207
noncomputable def c2816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff33f3cfff330c8f3200000310c37c33
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2816t⟩
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  decide +kernel
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 10197509207
noncomputable def c2817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc800e30c8f3233c830d3c3433100000313034032
noncomputable def c2817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf033cccff33fff3f03ff33f0ccf33f3cff0f
noncomputable def c2817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2817tl c2817tr
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2817t⟩
theorem c2817tl_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tl.values = true := by
  decide +kernel
theorem c2817tr_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tr.values = true := by
  decide +kernel
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2817tl c2817tr (by decide +kernel) c2817tl_closed c2817tr_closed
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 10229509207
noncomputable def c2818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff200f8f3200c8c3233c8c0d0c3403100000c00cc4f0d
noncomputable def c2818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf033cccff33fff3f03ff33f0ccf33f3cff0f
noncomputable def c2818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2818tl c2818tr
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2818t⟩
theorem c2818tl_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818tl.values = true := by
  decide +kernel
theorem c2818tr_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818tr.values = true := by
  decide +kernel
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2818tl c2818tr (by decide +kernel) c2818tl_closed c2818tr_closed
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 10181541207
noncomputable def c2819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333fc32fcf4c32f03833d33c7cf130c4000c000031f0c4f3d
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2819t⟩
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  decide +kernel
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 10213541207
noncomputable def c2820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7cf130f7c310003c0000c4cf1
noncomputable def c2820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fc323cf7f3d30cbc3e
noncomputable def c2820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2820tl c2820tr
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2820t⟩
theorem c2820tl_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tl.values = true := by
  decide +kernel
theorem c2820tr_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tr.values = true := by
  decide +kernel
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2820tl c2820tr (by decide +kernel) c2820tl_closed c2820tr_closed
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 10178373367
noncomputable def c2821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc83323cf4c323cc833130f40cc00000c000c433d
noncomputable def c2821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fff3f03fcf3fccccf33fcff0f
noncomputable def c2821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2821tl c2821tr
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2821t⟩
theorem c2821tl_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tl.values = true := by
  decide +kernel
theorem c2821tr_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tr.values = true := by
  decide +kernel
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2821tl c2821tr (by decide +kernel) c2821tl_closed c2821tr_closed
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 10178373567
noncomputable def c2822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c833d3cf4c3200c433100000c003f0c3d
noncomputable def c2822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff33fcbc33fccfc0f
noncomputable def c2822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2822tl c2822tr
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2822t⟩
theorem c2822tl_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tl.values = true := by
  decide +kernel
theorem c2822tr_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tr.values = true := by
  decide +kernel
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2822tl c2822tr (by decide +kernel) c2822tl_closed c2822tr_closed
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 10178389207
noncomputable def c2823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3c3cccfffcff33f3ccc0f03c8c323cc803d00000310cf7c33
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2823t⟩
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  decide +kernel
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 11464645207
noncomputable def c2824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c30ecc3bc3303c4c320000031c0c4c0e
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2824t⟩
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824t.values = true := by
  decide +kernel
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 11477445207
noncomputable def c2825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff33f3cfff33cc830e000003130cbc33
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2825t⟩
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825t.values = true := by
  decide +kernel
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 11480645207
noncomputable def c2826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff33f3cfff33cc830e000003130cbc33
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2826t⟩
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826t.values = true := by
  decide +kernel
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 11493461207
noncomputable def c2827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccfccfbc3330fb30d30c833e303703103c4cc00003c0000c430d
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2827t⟩
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827t.values = true := by
  decide +kernel
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 11493493207
noncomputable def c2828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff33cc830d30c8fc00000cc000c433e
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2828t⟩
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828t.values = true := by
  decide +kernel
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 11493541207
noncomputable def c2829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf4cf1f3c4c3df3000310003c003303c31
noncomputable def c2829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff3ef0ccccff0f833efcf4c32f0c8f3e
noncomputable def c2829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2829tl c2829tr
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2829t⟩
theorem c2829tl_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tl.values = true := by
  decide +kernel
theorem c2829tr_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tr.values = true := by
  decide +kernel
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2829tl c2829tr (by decide +kernel) c2829tl_closed c2829tr_closed
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 11493589207
noncomputable def c2830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc803d0cf4c323300fc00000c003c00031
noncomputable def c2830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccffccfcf300f833ef0cfff3
noncomputable def c2830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2830tl c2830tr
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2830t⟩
theorem c2830tl_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tl.values = true := by
  decide +kernel
theorem c2830tr_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tr.values = true := by
  decide +kernel
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2830tl c2830tr (by decide +kernel) c2830tl_closed c2830tr_closed
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 11496645207
noncomputable def c2831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffcf833e3cfbc33f0cbcf130cbc31000003133c7c3e
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2831t⟩
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  decide +kernel
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 11509445227
noncomputable def c2832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc8c3200c43313cc800c0c300c000003000f000cc
noncomputable def c2832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fcf3ffcfc330cf8f3efccfc0f
noncomputable def c2832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2832tl c2832tr
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2832t⟩
theorem c2832tl_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tl.values = true := by
  decide +kernel
theorem c2832tr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tr.values = true := by
  decide +kernel
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2832tl c2832tr (by decide +kernel) c2832tl_closed c2832tr_closed
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 11509445267
noncomputable def c2833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30f8f3233c8ff200c433100000c00330c32
noncomputable def c2833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff33cfbc33fccfc0f
noncomputable def c2833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2833tl c2833tr
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2833t⟩
theorem c2833tl_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tl.values = true := by
  decide +kernel
theorem c2833tr_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tr.values = true := by
  decide +kernel
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2833tl c2833tr (by decide +kernel) c2833tl_closed c2833tr_closed
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 11509445287
noncomputable def c2834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccf3e30ccc3e33c8ff20cf833200c8c3200c400003000cc0cc4f32
noncomputable def c2834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333ff0f033fccff03fff3003fcf3fccccf33fcc30f
noncomputable def c2834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2834tl c2834tr
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2834t⟩
theorem c2834tl_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tl.values = true := by
  decide +kernel
theorem c2834tr_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tr.values = true := by
  decide +kernel
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2834tl c2834tr (by decide +kernel) c2834tl_closed c2834tr_closed
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 11509445327
noncomputable def c2835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff230f8c323cc8cf2033003100003000300331
noncomputable def c2835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff33cfbc33fccfc0f
noncomputable def c2835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2835tl c2835tr
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2835t⟩
theorem c2835tl_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tl.values = true := by
  decide +kernel
theorem c2835tr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tr.values = true := by
  decide +kernel
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2835tl c2835tr (by decide +kernel) c2835tl_closed c2835tr_closed
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 11509445347
noncomputable def c2836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0cf8f3233c8ff200c433100000c00330c32
noncomputable def c2836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0ff0cff33f3cff0f
noncomputable def c2836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2836tl c2836tr
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2836t⟩
theorem c2836tl_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tl.values = true := by
  decide +kernel
theorem c2836tr_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tr.values = true := by
  decide +kernel
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2836tl c2836tr (by decide +kernel) c2836tl_closed c2836tr_closed
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 11509445367
noncomputable def c2837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e3cf8ff23cc8cf230f833130c80cc00000c000c4332
noncomputable def c2837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fff3f03fcf3fccccf33fcff0f
noncomputable def c2837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2837tl c2837tr
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2837t⟩
theorem c2837tl_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837tl.values = true := by
  decide +kernel
theorem c2837tr_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837tr.values = true := by
  decide +kernel
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2837tl c2837tr (by decide +kernel) c2837tl_closed c2837tr_closed
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 11509445387
noncomputable def c2838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf8f3e33c8ff230f833130c80cc00000c000c4f32
noncomputable def c2838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33c3f3ffcc0f30ccff33f3cfc0f
noncomputable def c2838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2838tl c2838tr
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2838t⟩
theorem c2838tl_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838tl.values = true := by
  decide +kernel
theorem c2838tr_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838tr.values = true := by
  decide +kernel
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2838tl c2838tr (by decide +kernel) c2838tl_closed c2838tr_closed
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 11509445467
noncomputable def c2839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0cf8f3233c8ff200c433100000c003f0c32
noncomputable def c2839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0ff0cff33f3cff0f
noncomputable def c2839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2839tl c2839tr
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2839t⟩
theorem c2839tl_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tl.values = true := by
  decide +kernel
theorem c2839tr_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tr.values = true := by
  decide +kernel
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2839tl c2839tr (by decide +kernel) c2839tl_closed c2839tr_closed
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 11509445487
noncomputable def c2840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f833e33c8ff200f833130c80fc00000c000c4f32
noncomputable def c2840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33cc0ff03fcf3f0cff33ffccf0f
noncomputable def c2840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2840tl c2840tr
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2840t⟩
theorem c2840tl_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840tl.values = true := by
  decide +kernel
theorem c2840tr_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840tr.values = true := by
  decide +kernel
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2840tl c2840tr (by decide +kernel) c2840tl_closed c2840tr_closed
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 11509445527
noncomputable def c2841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff230f8c323cc8cf203f003100000c00f00331
noncomputable def c2841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff33cfbc33fccfc0f
noncomputable def c2841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2841tl c2841tr
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2841t⟩
theorem c2841tl_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tl.values = true := by
  decide +kernel
theorem c2841tr_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tr.values = true := by
  decide +kernel
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2841tl c2841tr (by decide +kernel) c2841tl_closed c2841tr_closed
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 11509445547
noncomputable def c2842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0cf8cf230c8f323fc80310cc40fc00000c00ff03f1
noncomputable def c2842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fcf3ffcfc3333f8ffefccfc0f
noncomputable def c2842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2842tl c2842tr
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2842t⟩
theorem c2842tl_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tl.values = true := by
  decide +kernel
theorem c2842tr_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tr.values = true := by
  decide +kernel
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2842tl c2842tr (by decide +kernel) c2842tl_closed c2842tr_closed
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 11509445567
noncomputable def c2843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff230f8f3233c83f200c433100000c003f0c32
noncomputable def c2843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff33cfbc33fccfc0f
noncomputable def c2843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2843tl c2843tr
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2843t⟩
theorem c2843tl_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tl.values = true := by
  decide +kernel
theorem c2843tr_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tr.values = true := by
  decide +kernel
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2843tl c2843tr (by decide +kernel) c2843tl_closed c2843tr_closed
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 11509445587
noncomputable def c2844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0cf8f3233c8ff200c433100000c003f0c32
noncomputable def c2844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf0fcfff3f0cff33f3cfc0f
noncomputable def c2844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2844tl c2844tr
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2844t⟩
theorem c2844tl_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tl.values = true := by
  decide +kernel
theorem c2844tr_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tr.values = true := by
  decide +kernel
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2844tl c2844tr (by decide +kernel) c2844tl_closed c2844tr_closed
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 11512693207
noncomputable def c2845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fff3333ff333cfbc33f3ccc3e30c8f3203c40000c00031033433e
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2845t⟩
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845t.values = true := by
  decide +kernel
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 11512773207
noncomputable def c2846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff230f8c323cc8cf20cc40f100003c000c40fd
noncomputable def c2846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff33cfbc33fccfc0f
noncomputable def c2846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2846tl c2846tr
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2846t⟩
theorem c2846tl_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tl.values = true := by
  decide +kernel
theorem c2846tr_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tr.values = true := by
  decide +kernel
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2846tl c2846tr (by decide +kernel) c2846tl_closed c2846tr_closed
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 15298261287
noncomputable def c2847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb031003700d3333ccc0000c00f030031
noncomputable def c2847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc0fccfff0cccf3f3cfcff
noncomputable def c2847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2847tl c2847tr
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2847t⟩
theorem c2847tl_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tl.values = true := by
  decide +kernel
theorem c2847tr_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tr.values = true := by
  decide +kernel
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2847tl c2847tr (by decide +kernel) c2847tl_closed c2847tr_closed
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 15298309287
noncomputable def c2848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3200c800dc03703200c4cccf330c0c0000c00f033031
noncomputable def c2848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff03f03fccf330cfc33f3cf0ff
noncomputable def c2848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2848tl c2848tr
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2848t⟩
theorem c2848tl_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tl.values = true := by
  decide +kernel
theorem c2848tr_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tr.values = true := by
  decide +kernel
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2848tl c2848tr (by decide +kernel) c2848tl_closed c2848tr_closed
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 15298341287
noncomputable def c2849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30cb03130c403d3333ccc0000c00f030031
noncomputable def c2849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3fff3cf03fc0cfc3333cccff
noncomputable def c2849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2849tl c2849tr
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2849t⟩
theorem c2849tl_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849tl.values = true := by
  decide +kernel
theorem c2849tr_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849tr.values = true := by
  decide +kernel
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2849tl c2849tr (by decide +kernel) c2849tl_closed c2849tr_closed
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 15298245327
noncomputable def c2850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc32f0cfc0c000000c3030031
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2850t⟩
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850t.values = true := by
  decide +kernel
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 15317445367
noncomputable def c2851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff33fcc330038c0ef0cc03100c8c0c000000cf030c32
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2851t⟩
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  decide +kernel
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 15355845367
noncomputable def c2852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f80fef0ccc320003c0c00c43f2
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2852t⟩
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  decide +kernel
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 15298245527
noncomputable def c2853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff00ffc00ff033fc3cff030fc3c3f0f03c000000fc0fc0f3f0fc
noncomputable def c2853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff3c0cc30ff3c3fc30320cfc800313fff3fffc03cc43ff2
noncomputable def c2853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2853tl c2853tr
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2853t⟩
theorem c2853tl_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tl.values = true := by
  decide +kernel
theorem c2853tr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tr.values = true := by
  decide +kernel
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2853tl c2853tr (by decide +kernel) c2853tl_closed c2853tr_closed
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 15349445567
noncomputable def c2854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffe0fc8cfef0cfffc00c7cfc0003c3c0ff0c32
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2854t⟩
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854t.values = true := by
  decide +kernel
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 15355845567
noncomputable def c2855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffe33f83fef0cc03130cbcfc0003c3cfff03f2
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2855t⟩
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855t.values = true := by
  decide +kernel
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 16578277207
noncomputable def c2856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfccd30cbc3230c7c0d0000031c0c4ccd
noncomputable def c2856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff33cfcf3c0ffcff
noncomputable def c2856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2856tl c2856tr
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2856t⟩
theorem c2856tl_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856tl.values = true := by
  decide +kernel
theorem c2856tr_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856tr.values = true := by
  decide +kernel
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2856tl c2856tr (by decide +kernel) c2856tl_closed c2856tr_closed
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
noncomputable def c2857M : Machine 4 := unpackMachine4 16578293387
noncomputable def c2857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff00ffc32f0ccc3ff034c31f0c7c0c0000c0c00c4c32
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2857t⟩
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857t.values = true := by
  decide +kernel
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 16578293527
noncomputable def c2858tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0fc3c3ccf0ff3c0c0f0f03c0000003c003f003c3c
noncomputable def c2858tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30dfc034fc0dff0340f310f3f003fc000c4f00d
noncomputable def c2858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c2858tll c2858tlr
noncomputable def c2858trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc830320f0c833f2ff337f3cd3fc37ff0dfc337ffcd
noncomputable def c2858trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff0f3fcfcff3cffc30ff3f0ccf3333fcccf0ff
noncomputable def c2858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2858trl c2858trr
noncomputable def c2858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c2858tl c2858tr
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2858t⟩
theorem c2858tll_closed : every (GhostNGram.checkLocal c2858M c2858S 2) c2858tll.values = true := by
  decide +kernel
theorem c2858tlr_closed : every (GhostNGram.checkLocal c2858M c2858S 2) c2858tlr.values = true := by
  decide +kernel
theorem c2858tl_closed : every (GhostNGram.checkLocal c2858M c2858S 2) c2858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c2858tll c2858tlr (by decide +kernel) c2858tll_closed c2858tlr_closed
theorem c2858trl_closed : every (GhostNGram.checkLocal c2858M c2858S 2) c2858trl.values = true := by
  decide +kernel
theorem c2858trr_closed : every (GhostNGram.checkLocal c2858M c2858S 2) c2858trr.values = true := by
  decide +kernel
theorem c2858tr_closed : every (GhostNGram.checkLocal c2858M c2858S 2) c2858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2858trl c2858trr (by decide +kernel) c2858trl_closed c2858trr_closed
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 2) c2858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c2858tl c2858tr (by decide +kernel) c2858tl_closed c2858tr_closed
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 16578293547
noncomputable def c2859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffcf333ffc3330c8f32fccc0cdf037f0d3cf00000c00c3c00c7ccd
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2859t⟩
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859t.values = true := by
  decide +kernel
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 16578373327
noncomputable def c2860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3dfcf4fcc000030c3330031
noncomputable def c2860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffff333fff3330c8f32f0cfcf3
noncomputable def c2860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2860tl c2860tr
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2860t⟩
theorem c2860tl_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860tl.values = true := by
  decide +kernel
theorem c2860tr_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860tr.values = true := by
  decide +kernel
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2860tl c2860tr (by decide +kernel) c2860tl_closed c2860tr_closed
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 16578373427
noncomputable def c2861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30c8c3df0f7c33f3f00fc33f0c3c0003c00f0f0031
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2861t⟩
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861t.values = true := by
  decide +kernel
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 16578373527
noncomputable def c2862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331f0f7ffc00c7c31f3f03fc00003c033f0ffc
noncomputable def c2862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3f33ffcff33c8ff2fff4c32f0cbc33
noncomputable def c2862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2862tl c2862tr
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2862t⟩
theorem c2862tl_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tl.values = true := by
  decide +kernel
theorem c2862tr_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tr.values = true := by
  decide +kernel
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2862tl c2862tr (by decide +kernel) c2862tl_closed c2862tr_closed
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 17877445327
noncomputable def c2863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc0ef0cc031000000c3030c32
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2863t⟩
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863t.values = true := by
  decide +kernel
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 17877445367
noncomputable def c2864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc0ef0ccc320000c0c00c400e
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2864t⟩
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  decide +kernel
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 17877445527
noncomputable def c2865tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f3c3c00003c030f0f3c
noncomputable def c2865tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc323cc83313ff3ffc00c4c32
noncomputable def c2865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2865tll c2865tlr
noncomputable def c2865trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcceff3bc0ef3c8ff2ffcbf0e
noncomputable def c2865trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff3cfff3f0fccff
noncomputable def c2865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2865trl c2865trr
noncomputable def c2865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2865tl c2865tr
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2865t⟩
theorem c2865tll_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tll.values = true := by
  decide +kernel
theorem c2865tlr_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tlr.values = true := by
  decide +kernel
theorem c2865tl_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2865tll c2865tlr (by decide +kernel) c2865tll_closed c2865tlr_closed
theorem c2865trl_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865trl.values = true := by
  decide +kernel
theorem c2865trr_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865trr.values = true := by
  decide +kernel
theorem c2865tr_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2865trl c2865trr (by decide +kernel) c2865trl_closed c2865trr_closed
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2865tl c2865tr (by decide +kernel) c2865tl_closed c2865tr_closed
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 17877445567
noncomputable def c2866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffcf333ffc33033bccefccfc0e30c8f323cf00000c00c3c00c7f0e
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2866t⟩
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  decide +kernel
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 17893517207
noncomputable def c2867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffc3300ffc3ff0cbc0d30c80310003c003037c3e
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2867t⟩
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867t.values = true := by
  decide +kernel
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 17893597207
noncomputable def c2868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc3303ffc3d30c80310003c0030f4c3e
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2868t⟩
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868t.values = true := by
  decide +kernel
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 17909445327
noncomputable def c2869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8c323cc8fcc000030c3330031
noncomputable def c2869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffff333fff33f3fbffef0cfcf3
noncomputable def c2869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2869tl c2869tr
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2869t⟩
theorem c2869tl_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869tl.values = true := by
  decide +kernel
theorem c2869tr_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869tr.values = true := by
  decide +kernel
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2869tl c2869tr (by decide +kernel) c2869tl_closed c2869tr_closed
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 17909445367
noncomputable def c2870tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4fccff300313333ccc00000c003303cc
noncomputable def c2870tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3c8ff2ffcbf32f0c83323cc8cf2
noncomputable def c2870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2870tll c2870tlr
noncomputable def c2870trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3fffbc33fccfcfe3cfbf3e33f8ffe
noncomputable def c2870trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f3fcfff3f0fccff
noncomputable def c2870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2870trl c2870trr
noncomputable def c2870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2870tl c2870tr
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2870t⟩
theorem c2870tll_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tll.values = true := by
  decide +kernel
theorem c2870tlr_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tlr.values = true := by
  decide +kernel
theorem c2870tl_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2870tll c2870tlr (by decide +kernel) c2870tll_closed c2870tlr_closed
theorem c2870trl_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870trl.values = true := by
  decide +kernel
theorem c2870trr_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870trr.values = true := by
  decide +kernel
theorem c2870tr_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2870trl c2870trr (by decide +kernel) c2870trl_closed c2870trr_closed
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2870tl c2870tr (by decide +kernel) c2870tl_closed c2870tr_closed
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 17909445527
noncomputable def c2871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbffc00c4331f3f03fc00003c033f0ffc
noncomputable def c2871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3f33ffcfff3fbffe33c8ff2f0fbc33
noncomputable def c2871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2871tl c2871tr
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2871t⟩
theorem c2871tl_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tl.values = true := by
  decide +kernel
theorem c2871tr_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tr.values = true := by
  decide +kernel
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2871tl c2871tr (by decide +kernel) c2871tl_closed c2871tr_closed
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 17909445567
noncomputable def c2872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8cf200c433130c83fc3ff0cfc00003c0f3f3ffc
noncomputable def c2872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfe3fcbc3e0ffbc33
noncomputable def c2872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2872tl c2872tr
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2872t⟩
theorem c2872tl_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tl.values = true := by
  decide +kernel
theorem c2872tr_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tr.values = true := by
  decide +kernel
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2872tl c2872tr (by decide +kernel) c2872tl_closed c2872tr_closed
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c2873M : Machine 4 := unpackMachine4 21698245227
noncomputable def c2873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc32f0cc3cc000000c0330031
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2873t⟩
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873t.values = true := by
  decide +kernel
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 21698253247
noncomputable def c2874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc32f0cc031000000c0f300cd
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2874t⟩
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874t.values = true := by
  decide +kernel
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 21698261247
noncomputable def c2875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc32f0cc00d00003cc00c40cd
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2875t⟩
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875t.values = true := by
  decide +kernel
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 21698293247
noncomputable def c2876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff330c80cd0f343cc000030000c4f32
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2876t⟩
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  decide +kernel
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 21698309247
noncomputable def c2877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c83320f340cdc3373cd0cc4fcc00c4ccc00003c00f3300d
noncomputable def c2877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcf33fcfc3333c8ff233cfff3
noncomputable def c2877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2877tl c2877tr
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2877t⟩
theorem c2877tl_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877tl.values = true := by
  decide +kernel
theorem c2877tr_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877tr.values = true := by
  decide +kernel
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2877tl c2877tr (by decide +kernel) c2877tl_closed c2877tr_closed
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 21698333247
noncomputable def c2878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0fd30cbc33cf300310000c0c0f33031
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2878t⟩
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878t.values = true := by
  decide +kernel
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 21698341247
noncomputable def c2879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333fcc3203f70fdf0cbc3100c70313f300000f333ccff30c3d
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2879t⟩
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879t.values = true := by
  decide +kernel
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 21698389247
noncomputable def c2880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2f0cc0fd00003cc00c4c32
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2880t⟩
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880t.values = true := by
  decide +kernel
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 21701445267
noncomputable def c2881tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f33000c00f3303cc30f03c3c00000003c0c0f00000c
noncomputable def c2881tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cc40f31c3cc4cf31fcf3000310cf3333cc3cf330031
noncomputable def c2881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c2881tll c2881tlr
noncomputable def c2881trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33b33f23cfcbf3f2000c83032cfcc4ff31ffcc433f2
noncomputable def c2881trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fc30ffcc3fcf0ff3c0cc00ff3033bc0ce0c0cf00ff
noncomputable def c2881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c2881trl c2881trr
noncomputable def c2881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c2881tl c2881tr
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2881t⟩
theorem c2881tll_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881tll.values = true := by
  decide +kernel
theorem c2881tlr_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881tlr.values = true := by
  decide +kernel
theorem c2881tl_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c2881tll c2881tlr (by decide +kernel) c2881tll_closed c2881tlr_closed
theorem c2881trl_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881trl.values = true := by
  decide +kernel
theorem c2881trr_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881trr.values = true := by
  decide +kernel
theorem c2881tr_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c2881trl c2881trr (by decide +kernel) c2881trl_closed c2881trr_closed
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c2881tl c2881tr (by decide +kernel) c2881tl_closed c2881tr_closed
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 21707845267
noncomputable def c2882tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3303cc30f33c3cc30f03c3c00000003c0c0f0003cc
noncomputable def c2882tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc4cf31f3cc43f31c00c40f313cf33f3cc000c70f31
noncomputable def c2882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c2882tll c2882tlr
noncomputable def c2882trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33bf3f20003b000e0cfcb33f2ffcc400320c0c8f3f2
noncomputable def c2882trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fc30ffcc3fcf0ff3c0cc00ff3033bc0ce0c0cf00ff
noncomputable def c2882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c2882trl c2882trr
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2882t⟩
theorem c2882tll_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882tll.values = true := by
  decide +kernel
theorem c2882tlr_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882tlr.values = true := by
  decide +kernel
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c2882tll c2882tlr (by decide +kernel) c2882tll_closed c2882tlr_closed
theorem c2882trl_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882trl.values = true := by
  decide +kernel
theorem c2882trr_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882trr.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c2882trl c2882trr (by decide +kernel) c2882trl_closed c2882trr_closed
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 21711045267
noncomputable def c2883tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfc030f03c3c003f03c0c00000000c03030003c0
noncomputable def c2883tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcc3cf33f3cc03f3003cc0c330f0ccfc33033cc
noncomputable def c2883tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249792) c2883tlll c2883tllr
noncomputable def c2883tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff31fccc40f310fcc43331fff30003100cc4f331
noncomputable def c2883tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc8f3f2fcfcbf0f20c0c830f23c3c833f2
noncomputable def c2883tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c2883tlrl c2883tlrr
noncomputable def c2883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c2883tll c2883tlr
noncomputable def c2883trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cef033803ce30f3800cefffc8c00ef0038c0ce
noncomputable def c2883trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfcfc0f30cfccf03333f3bcfcec00ccc0f3
noncomputable def c2883trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c2883trll c2883trlr
noncomputable def c2883trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ffc03fc30ff3c3fff03f000ff003f3c0fc00ff
noncomputable def c2883trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffc0fffc0ffcf3fffcfff0fff
noncomputable def c2883trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1023) c2883trrl c2883trrr
noncomputable def c2883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c2883trl c2883trr
noncomputable def c2883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c2883tl c2883tr
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2883t⟩
theorem c2883tlll_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tlll.values = true := by
  decide +kernel
theorem c2883tllr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tllr.values = true := by
  decide +kernel
theorem c2883tll_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249792) c2883tlll c2883tllr (by decide +kernel) c2883tlll_closed c2883tllr_closed
theorem c2883tlrl_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tlrl.values = true := by
  decide +kernel
theorem c2883tlrr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tlrr.values = true := by
  decide +kernel
theorem c2883tlr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c2883tlrl c2883tlrr (by decide +kernel) c2883tlrl_closed c2883tlrr_closed
theorem c2883tl_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c2883tll c2883tlr (by decide +kernel) c2883tll_closed c2883tlr_closed
theorem c2883trll_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883trll.values = true := by
  decide +kernel
theorem c2883trlr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883trlr.values = true := by
  decide +kernel
theorem c2883trl_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c2883trll c2883trlr (by decide +kernel) c2883trll_closed c2883trlr_closed
theorem c2883trrl_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883trrl.values = true := by
  decide +kernel
theorem c2883trrr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883trrr.values = true := by
  decide +kernel
theorem c2883trr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1023) c2883trrl c2883trrr (by decide +kernel) c2883trrl_closed c2883trrr_closed
theorem c2883tr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c2883trl c2883trr (by decide +kernel) c2883trl_closed c2883trr_closed
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c2883tl c2883tr (by decide +kernel) c2883tl_closed c2883tr_closed
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 21717445267
noncomputable def c2884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff30338c323cc83cc000030000c43ce
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2884t⟩
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  decide +kernel
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 21720645267
noncomputable def c2885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3313cc403130c7c310f30fcc0000cccf333fcc
noncomputable def c2885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff0cef0cfc3ff3cb00e30cbc3233c80ce
noncomputable def c2885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2885tl c2885tr
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2885t⟩
theorem c2885tl_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885tl.values = true := by
  decide +kernel
theorem c2885tr_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885tr.values = true := by
  decide +kernel
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2885tl c2885tr (by decide +kernel) c2885tl_closed c2885tr_closed
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 21723845267
noncomputable def c2886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0380ce33c83323cc8ff20cc4fcc00c4ccc00003c00f30c32
noncomputable def c2886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcf33fcfc330f3b3ce33cfff3
noncomputable def c2886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2886tl c2886tr
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2886t⟩
theorem c2886tl_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tl.values = true := by
  decide +kernel
theorem c2886tr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tr.values = true := by
  decide +kernel
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2886tl c2886tr (by decide +kernel) c2886tl_closed c2886tr_closed
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 21727045267
noncomputable def c2887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffff333ffcf3fccc0f30fcfc3303383ce30c80000f300313cc8333
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2887t⟩
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  decide +kernel
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 21739845267
noncomputable def c2888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccff03fbc3230fb0fec0c7fcc00c73cc00003cc3f30c32
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2888t⟩
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  decide +kernel
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 21743045267
noncomputable def c2889tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f30c3cc30333c0cc00f33c3c00033303c00000003c030f0300cc
noncomputable def c2889tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf310fcc40f31c3cc4cf31fcf3000310cf3333cc3cf330031
noncomputable def c2889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c2889tll c2889tlr
noncomputable def c2889trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfec03fbf3f2000fb003e0cfcb33f23fcc7ff310c0c8f3f2
noncomputable def c2889trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3ff00ff0c3ff30ff0c0ff303ff03f830333c0cc00ff
noncomputable def c2889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c2889trl c2889trr
noncomputable def c2889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c2889tl c2889tr
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2889t⟩
theorem c2889tll_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tll.values = true := by
  decide +kernel
theorem c2889tlr_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tlr.values = true := by
  decide +kernel
theorem c2889tl_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c2889tll c2889tlr (by decide +kernel) c2889tll_closed c2889tlr_closed
theorem c2889trl_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889trl.values = true := by
  decide +kernel
theorem c2889trr_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889trr.values = true := by
  decide +kernel
theorem c2889tr_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c2889trl c2889trr (by decide +kernel) c2889trl_closed c2889trr_closed
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c2889tl c2889tr (by decide +kernel) c2889tl_closed c2889tr_closed
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 21755845267
noncomputable def c2890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0fef0ccc3200003cc00c43f2
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2890t⟩
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890t.values = true := by
  decide +kernel
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 21759045267
noncomputable def c2891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ffbc330fccc3200003cc00c40fe
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2891t⟩
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  decide +kernel
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 21698309287
noncomputable def c2892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cccf23fc8c320c340323cc80310f30fcc3f0000033003c03330331
noncomputable def c2892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0ffff3ff0ff33fffccf33fccfcf3c0fc0ff
noncomputable def c2892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2892tl c2892tr
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2892t⟩
theorem c2892tl_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tl.values = true := by
  decide +kernel
theorem c2892tr_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tr.values = true := by
  decide +kernel
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2892tl c2892tr (by decide +kernel) c2892tl_closed c2892tr_closed
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 21698389287
noncomputable def c2893tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc0330ccc0f303c000000c03300fc0
noncomputable def c2893tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccf23fc8f320cc433d30c80f2
noncomputable def c2893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2893tll c2893tlr
noncomputable def c2893trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff0fc33fccff03ff3cfff300fcc3f
noncomputable def c2893trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c2893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16191) c2893trl c2893trr
noncomputable def c2893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2893tl c2893tr
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2893t⟩
theorem c2893tll_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tll.values = true := by
  decide +kernel
theorem c2893tlr_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tlr.values = true := by
  decide +kernel
theorem c2893tl_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2893tll c2893tlr (by decide +kernel) c2893tll_closed c2893tlr_closed
theorem c2893trl_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893trl.values = true := by
  decide +kernel
theorem c2893trr_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893trr.values = true := by
  decide +kernel
theorem c2893tr_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16191) c2893trl c2893trr (by decide +kernel) c2893trl_closed c2893trr_closed
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2893tl c2893tr (by decide +kernel) c2893tl_closed c2893tr_closed
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 21698245327
noncomputable def c2894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccfcf3ffccc323cc83cc000030000c7c33
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2894t⟩
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894t.values = true := by
  decide +kernel
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 21698309347
noncomputable def c2895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc8c320c340323cc8fcc00c4ccc00003c00f30331
noncomputable def c2895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03fccfff3ffff3f0fff33f0ccf33f3cff3f
noncomputable def c2895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2895tl c2895tr
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2895t⟩
theorem c2895tl_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tl.values = true := by
  decide +kernel
theorem c2895tr_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tr.values = true := by
  decide +kernel
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2895tl c2895tr (by decide +kernel) c2895tl_closed c2895tr_closed
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 21698389347
noncomputable def c2896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c8cf20cf4c323cc8fcc00c4ccc00000cc0f30331
noncomputable def c2896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcc3ff0ffcf3f0cff33ffccf3f
noncomputable def c2896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2896tl c2896tr
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2896t⟩
theorem c2896tl_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tl.values = true := by
  decide +kernel
theorem c2896tr_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tr.values = true := by
  decide +kernel
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2896tl c2896tr (by decide +kernel) c2896tl_closed c2896tr_closed
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 21701445367
noncomputable def c2897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80310cc4c3233303cc00000c00f00fcc
noncomputable def c2897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fc3ff33ccff33fc830ef0cfc3f
noncomputable def c2897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2897tl c2897tr
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2897t⟩
theorem c2897tl_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897tl.values = true := by
  decide +kernel
theorem c2897tr_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897tr.values = true := by
  decide +kernel
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2897tl c2897tr (by decide +kernel) c2897tl_closed c2897tr_closed
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 21707845367
noncomputable def c2898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c8cf20cc4c320cc83cc3f300cc00003c03330031
noncomputable def c2898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcff330ffc333fc830e33cfc3f
noncomputable def c2898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2898tl c2898tr
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2898t⟩
theorem c2898tl_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tl.values = true := by
  decide +kernel
theorem c2898tr_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tr.values = true := by
  decide +kernel
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2898tl c2898tr (by decide +kernel) c2898tl_closed c2898tr_closed
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 21711045367
noncomputable def c2899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc833130c83320f30fcc00003c03330031
noncomputable def c2899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fc3ff0fccff3f0cc0f333cfc3f
noncomputable def c2899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2899tl c2899tr
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2899t⟩
theorem c2899tl_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tl.values = true := by
  decide +kernel
theorem c2899tr_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tr.values = true := by
  decide +kernel
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2899tl c2899tr (by decide +kernel) c2899tl_closed c2899tr_closed
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 21717445367
noncomputable def c2900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff20c38f3230c833233c8fcc00c4ccc00003c00f30331
noncomputable def c2900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffff3f0ffcf3fccccf33fcff3f
noncomputable def c2900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2900tl c2900tr
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2900t⟩
theorem c2900tl_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tl.values = true := by
  decide +kernel
theorem c2900tr_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tr.values = true := by
  decide +kernel
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2900tl c2900tr (by decide +kernel) c2900tl_closed c2900tr_closed
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 21720645367
noncomputable def c2901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff20c38f3230c833233c8fcc00c4ccc00003c00f30331
noncomputable def c2901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffff3f0ffcf3fccccf33fcff3f
noncomputable def c2901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2901tl c2901tr
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2901t⟩
theorem c2901tl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tl.values = true := by
  decide +kernel
theorem c2901tr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tr.values = true := by
  decide +kernel
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2901tl c2901tr (by decide +kernel) c2901tl_closed c2901tr_closed
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 21723845367
noncomputable def c2902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc333fc830e3cc8c320cc8cf20cc4fcc00c4ccc00003c00f30032
noncomputable def c2902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3fff0fcff3ffcccf33ccff33f3cff3f
noncomputable def c2902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2902tl c2902tr
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2902t⟩
theorem c2902tl_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tl.values = true := by
  decide +kernel
theorem c2902tr_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tr.values = true := by
  decide +kernel
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2902tl c2902tr (by decide +kernel) c2902tl_closed c2902tr_closed
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 21727045367
noncomputable def c2903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3803333c83323cc8ff20cc4fcc00c4ccc00003c00f30c32
noncomputable def c2903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3ffffcc3f33fcccf3fccc0f3f3cfc3f
noncomputable def c2903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2903tl c2903tr
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2903t⟩
theorem c2903tl_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tl.values = true := by
  decide +kernel
theorem c2903tr_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tr.values = true := by
  decide +kernel
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2903tl c2903tr (by decide +kernel) c2903tl_closed c2903tr_closed
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 21739845367
noncomputable def c2904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c833130c83320f30fcc00003c03330031
noncomputable def c2904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff0ffcff30cfbc3333cfc3f
noncomputable def c2904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2904tl c2904tr
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2904t⟩
theorem c2904tl_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tl.values = true := by
  decide +kernel
theorem c2904tr_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tr.values = true := by
  decide +kernel
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2904tl c2904tr (by decide +kernel) c2904tl_closed c2904tr_closed
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 21743045367
noncomputable def c2905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c833130c83320f30fcc00003c03330031
noncomputable def c2905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff0ffcff30cfbc3333cfc3f
noncomputable def c2905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2905tl c2905tr
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2905t⟩
theorem c2905tl_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905tl.values = true := by
  decide +kernel
theorem c2905tr_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905tr.values = true := by
  decide +kernel
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2905tl c2905tr (by decide +kernel) c2905tl_closed c2905tr_closed
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 21749445367
noncomputable def c2906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc83320cc4c323cc83cc3f303c000000c03330031
noncomputable def c2906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffcff3ffcccf3f0cff33f3cfc3f
noncomputable def c2906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2906tl c2906tr
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2906t⟩
theorem c2906tl_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tl.values = true := by
  decide +kernel
theorem c2906tr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tr.values = true := by
  decide +kernel
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2906tl c2906tr (by decide +kernel) c2906tl_closed c2906tr_closed
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 21755845367
noncomputable def c2907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33e33c8ff23cc8c320cc80f200c43cc3f300cc00003c03330331
noncomputable def c2907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3fff0ffff330ffcf3fccccf33fccf3f
noncomputable def c2907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2907tl c2907tr
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2907t⟩
theorem c2907tl_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tl.values = true := by
  decide +kernel
theorem c2907tr_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tr.values = true := by
  decide +kernel
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2907tl c2907tr (by decide +kernel) c2907tl_closed c2907tr_closed
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 21759045367
noncomputable def c2908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfbc3333c83323cc8ff20cc4fcc00c4ccc00003c00f30c32
noncomputable def c2908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffcff3ffcfcf303cccf30fcfc3f
noncomputable def c2908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2908tl c2908tr
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2908t⟩
theorem c2908tl_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tl.values = true := by
  decide +kernel
theorem c2908tr_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tr.values = true := by
  decide +kernel
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2908tl c2908tr (by decide +kernel) c2908tl_closed c2908tr_closed
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 21698245387
noncomputable def c2909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc0f3f3cfff30cccf32f0cc03100003cc30cbf33
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2909t⟩
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  decide +kernel
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 21698261427
noncomputable def c2910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff0cfc0003c00f0f3cfc
noncomputable def c2910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffc0d00c70313034c32
noncomputable def c2910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2910tl c2910tr
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2910t⟩
theorem c2910tl_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tl.values = true := by
  decide +kernel
theorem c2910tr_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tr.values = true := by
  decide +kernel
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2910tl c2910tr (by decide +kernel) c2910tl_closed c2910tr_closed
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 21698341427
noncomputable def c2911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc0003c00f0f3cfc
noncomputable def c2911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcc32f0c4c3df0f7c32
noncomputable def c2911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2911tl c2911tr
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2911t⟩
theorem c2911tl_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tl.values = true := by
  decide +kernel
theorem c2911tr_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tr.values = true := by
  decide +kernel
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2911tl c2911tr (by decide +kernel) c2911tl_closed c2911tr_closed
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 21698253447
noncomputable def c2912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333fcc323337ccdf0cb031fff0031cff0000c0f03fc3ff0c31
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2912t⟩
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  decide +kernel
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 21698261447
noncomputable def c2913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcccd30cbc3300c703100003fccff300d
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2913t⟩
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  decide +kernel
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 21698333447
noncomputable def c2914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cbcfd30cbc33f0c7ffc00c43fc0003c3c3ff0cfd
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2914t⟩
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  decide +kernel
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 21698341447
noncomputable def c2915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cbcfd30cbc33f0f4031f0c4ffc00003fcfff0cfd
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2915t⟩
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  decide +kernel
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 21701445467
noncomputable def c2916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc32333bc33cff0031000303c0ff3031
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2916t⟩
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  decide +kernel
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 21707845467
noncomputable def c2917tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff303fc30ff3c3fc30f03c3c00000003c0c0f0003fc
noncomputable def c2917tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc4cf31f3cc43f31c00c40f313cff3f3fc000c70f31
noncomputable def c2917tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c2917tll c2917tlr
noncomputable def c2917trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33bf3f23003bc00e0cfcb33f2ffcc700320c0c8f3f2
noncomputable def c2917trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fc30ffcc3fcf0ff3c0cc00ff3c33bf0ce0c0cf00ff
noncomputable def c2917tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2917trl c2917trr
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2917t⟩
theorem c2917tll_closed : every (GhostNGram.checkLocal c2917M c2917S 2) c2917tll.values = true := by
  decide +kernel
theorem c2917tlr_closed : every (GhostNGram.checkLocal c2917M c2917S 2) c2917tlr.values = true := by
  decide +kernel
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 2) c2917tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c2917tll c2917tlr (by decide +kernel) c2917tll_closed c2917tlr_closed
theorem c2917trl_closed : every (GhostNGram.checkLocal c2917M c2917S 2) c2917trl.values = true := by
  decide +kernel
theorem c2917trr_closed : every (GhostNGram.checkLocal c2917M c2917S 2) c2917trr.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 2) c2917tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2917trl c2917trr (by decide +kernel) c2917trl_closed c2917trr_closed
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 2) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 21717445467
noncomputable def c2918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0cf0f3c0000c3cf0f3f3c
noncomputable def c2918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffccef0cfc3ff3cbc0e30cbc3233c8cce
noncomputable def c2918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2918tl c2918tr
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2918t⟩
theorem c2918tl_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tl.values = true := by
  decide +kernel
theorem c2918tr_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tr.values = true := by
  decide +kernel
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2918tl c2918tr (by decide +kernel) c2918tl_closed c2918tr_closed
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 21723845467
noncomputable def c2919tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80310cc43fc00003c033f0ffc
noncomputable def c2919tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3bc0e0c3800e3cc8cf23fc8c0e
noncomputable def c2919tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2919tll c2919tlr
noncomputable def c2919trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfc333ccffce333bcce3f38c33
noncomputable def c2919trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0ffffcfc3ffcfccff
noncomputable def c2919tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2919trl c2919trr
noncomputable def c2919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2919tl c2919tr
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2919t⟩
theorem c2919tll_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tll.values = true := by
  decide +kernel
theorem c2919tlr_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tlr.values = true := by
  decide +kernel
theorem c2919tl_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2919tll c2919tlr (by decide +kernel) c2919tll_closed c2919tlr_closed
theorem c2919trl_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919trl.values = true := by
  decide +kernel
theorem c2919trr_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919trr.values = true := by
  decide +kernel
theorem c2919tr_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2919trl c2919trr (by decide +kernel) c2919trl_closed c2919trr_closed
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2919tl c2919tr (by decide +kernel) c2919tl_closed c2919tr_closed
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 21727045467
noncomputable def c2920tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4ffc00c4cfc00000c003f03fc
noncomputable def c2920tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338f0efc38c0e3cc8cf23fcbc0e
noncomputable def c2920tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2920tll c2920tlr
noncomputable def c2920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33fcc3fffcc03ffcccfceff3bc33f3cfc3f
noncomputable def c2920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2920tl c2920tr
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2920t⟩
theorem c2920tll_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tll.values = true := by
  decide +kernel
theorem c2920tlr_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tlr.values = true := by
  decide +kernel
theorem c2920tl_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2920tll c2920tlr (by decide +kernel) c2920tll_closed c2920tlr_closed
theorem c2920tr_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tr.values = true := by
  decide +kernel
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2920tl c2920tr (by decide +kernel) c2920tl_closed c2920tr_closed
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 21733445467
noncomputable def c2921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfef0c8cfef0cfffc00c43fc0003c3c3ff0c32
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2921t⟩
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  decide +kernel
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 21739845467
noncomputable def c2922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfef0f8cfef0cc03130c8ffc00003fcfff3c32
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2922t⟩
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  decide +kernel
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 21743045467
noncomputable def c2923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff3fbc3e33fbc3300c4ffcfff3cfc0000cfc0ff0c32
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2923t⟩
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  decide +kernel
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 21749445467
noncomputable def c2924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff33fbc3300c40000ff0c32
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2924t⟩
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  decide +kernel
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 21755845467
noncomputable def c2925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe3ffbc3330c83f200003fc00c4cfe
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2925t⟩
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  decide +kernel
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 21759045467
noncomputable def c2926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2f0f833130c8cf20ff0ffc00003c033f0031
noncomputable def c2926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cfc3ff3f8ffefff8cff
noncomputable def c2926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2926tl c2926tr
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2926t⟩
theorem c2926tl_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tl.values = true := by
  decide +kernel
theorem c2926tr_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tr.values = true := by
  decide +kernel
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2926tl c2926tr (by decide +kernel) c2926tl_closed c2926tr_closed
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 21698245487
noncomputable def c2927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0cccff00c40000ff0c32
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2927t⟩
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  decide +kernel
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 21698245527
noncomputable def c2928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff33ffcfff0cccf23fcbc3f0cc4ffc00c4cfc00003c00ff0c32
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2928t⟩
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928t.values = true := by
  decide +kernel
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 21717445547
noncomputable def c2929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3203c43f130c83fc000003c0cf0031
noncomputable def c2929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3cfff333ffc333c38cce3f3bf33
noncomputable def c2929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2929tl c2929tr
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2929t⟩
theorem c2929tl_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tl.values = true := by
  decide +kernel
theorem c2929tr_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tr.values = true := by
  decide +kernel
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2929tl c2929tr (by decide +kernel) c2929tl_closed c2929tr_closed
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 21749445547
noncomputable def c2930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33f8ffef0cc3f100003fc00c4c32
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2930t⟩
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  decide +kernel
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 21755845547
noncomputable def c2931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff8ffef0ccc320fc803100003fc0fc4cfe
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2931t⟩
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  decide +kernel
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 21698245567
noncomputable def c2932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fcc3200003fc00c43f2
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2932t⟩
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932t.values = true := by
  decide +kernel
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 21698245587
noncomputable def c2933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0cc3f300c40000ff0c32
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2933t⟩
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  decide +kernel
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 22978253227
noncomputable def c2934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc32f0cc031000000c03303cd
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2934t⟩
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  decide +kernel
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 22978253247
noncomputable def c2935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc32f0cc00d00000cc00c43cd
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2935t⟩
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  decide +kernel
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 22978253327
noncomputable def c2936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff330c80310f340cc00003000f30f32
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2936t⟩
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  decide +kernel
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 22978253347
noncomputable def c2937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f313337c310cc4f31c330031000300c0330c31
noncomputable def c2937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcf2f0cfc3f30cbc320f34fcdff34cf2
noncomputable def c2937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2937tl c2937tr
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2937t⟩
theorem c2937tl_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tl.values = true := by
  decide +kernel
theorem c2937tr_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tr.values = true := by
  decide +kernel
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2937tl c2937tr (by decide +kernel) c2937tl_closed c2937tr_closed
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 22978253387
noncomputable def c2938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffff333ffcf3fccc0f30fcfc3330c8f3200c400003303cc0f34333
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2938t⟩
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  decide +kernel
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 22978253427
noncomputable def c2939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4031c0c4c3130f00fc0003000f0030fc
noncomputable def c2939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc32f0cccff3f37fcdf0343cdcf34c32
noncomputable def c2939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2939tl c2939tr
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2939t⟩
theorem c2939tl_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tl.values = true := by
  decide +kernel
theorem c2939tr_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tr.values = true := by
  decide +kernel
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2939tl c2939tr (by decide +kernel) c2939tl_closed c2939tr_closed
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 22978253447
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc0c4c31f0c70fc000300003f0031
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcc32cf34fcdff37c32
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 22978253527
noncomputable def c2941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4331c3f03fccff0fc0c0f0cc000000c00f000fc
noncomputable def c2941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc33f0fccff30c8cf233343cd3f34ff2
noncomputable def c2941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2941tl c2941tr
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2941t⟩
theorem c2941tl_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tl.values = true := by
  decide +kernel
theorem c2941tr_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tr.values = true := by
  decide +kernel
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2941tl c2941tr (by decide +kernel) c2941tl_closed c2941tr_closed
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 22978253567
noncomputable def c2942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2f0cc3cd00000fc00c4c32
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2942t⟩
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  decide +kernel
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 22978253587
noncomputable def c2943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30cbc330fcc03100000fc0ff03cd
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2943t⟩
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943t.values = true := by
  decide +kernel
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 22978261207
noncomputable def c2944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc32f0cc0cd000003100343cd
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2944t⟩
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  decide +kernel
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 22997469207
noncomputable def c2945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff30338c323cc803100003000f343ce
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2945t⟩
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  decide +kernel
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 23029469207
noncomputable def c2946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf230c80f20f340cd3334fcd0cc4fc000c4cc000000c00f0030d
noncomputable def c2946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcffcffb0fe0ffb03e3fc803e03fbc33
noncomputable def c2946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2946tl c2946tr
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2946t⟩
theorem c2946tl_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tl.values = true := by
  decide +kernel
theorem c2946tr_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tr.values = true := by
  decide +kernel
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2946tl c2946tr (by decide +kernel) c2946tl_closed c2946tr_closed
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 22978293207
noncomputable def c2947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccfcf3ffccc323cc803100003000f37c33
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2947t⟩
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  decide +kernel
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 22978301207
noncomputable def c2948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8fcd30c8f320c34ccd00000310cc43cd
noncomputable def c2948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffffcfc3ff0cff33f3cff3f
noncomputable def c2948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2948tl c2948tr
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2948t⟩
theorem c2948tl_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tl.values = true := by
  decide +kernel
theorem c2948tr_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tr.values = true := by
  decide +kernel
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2948tl c2948tr (by decide +kernel) c2948tl_closed c2948tr_closed
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 22978317207
noncomputable def c2949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc0f3f3cfff30cccf32f0cc3cd000003130cbf33
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2949t⟩
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  decide +kernel
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 22978333227
noncomputable def c2950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ff3fd30cbc3300c7031000300c33303fd
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2950t⟩
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  decide +kernel
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 22978333247
noncomputable def c2951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccff0ff73fd30cb03100f4ccc0000c0000c703d
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2951t⟩
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  decide +kernel
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 22978333327
noncomputable def c2952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff330c80310ff4ccc000030c3f30f32
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2952t⟩
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952t.values = true := by
  decide +kernel
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 22978333347
noncomputable def c2953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ff4c32f0cc0310000cc0333033d
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2953t⟩
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953t.values = true := by
  decide +kernel
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 22978333427
noncomputable def c2954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccfffff43fd3ff4c3230f7cfc00c7c3c0003c0033f3c3d
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2954t⟩
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954t.values = true := by
  decide +kernel
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 22978333447
noncomputable def c2955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30c8ffdfff7c33f0f403130f4cfc0003c00f3f03fd
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2955t⟩
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955t.values = true := by
  decide +kernel
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 22978333487
noncomputable def c2956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff30c8ffdfff7c33f3f403133f4cfc0003c3cf3f03fd
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2956t⟩
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956t.values = true := by
  decide +kernel
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
noncomputable def c2957M : Machine 4 := unpackMachine4 22978333527
noncomputable def c2957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4ffcfff003133f3cfc00003c0f0f03fc
noncomputable def c2957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3f33ffcff33c8ff20ff4ffd30cbc33
noncomputable def c2957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2957tl c2957tr
noncomputable def c2957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2957t⟩
theorem c2957tl_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957tl.values = true := by
  decide +kernel
theorem c2957tr_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957tr.values = true := by
  decide +kernel
theorem c2957t_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2957tl c2957tr (by decide +kernel) c2957tl_closed c2957tr_closed
noncomputable def c2957 : VerifiedNonhalting4 := ⟨c2957M,
  GhostNGram.check_neverHalts c2957M c2957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2957t_closed)⟩
noncomputable def c2958M : Machine 4 := unpackMachine4 22978333547
noncomputable def c2958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30cbc3300c400033f03fd
noncomputable def c2958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2958t⟩
theorem c2958t_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958t.values = true := by
  decide +kernel
noncomputable def c2958 : VerifiedNonhalting4 := ⟨c2958M,
  GhostNGram.check_neverHalts c2958M c2958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2958t_closed)⟩
noncomputable def c2959M : Machine 4 := unpackMachine4 22978341207
noncomputable def c2959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cbffd30cbc330ff4cfdf3f7c310000031f0f4ffd
noncomputable def c2959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2959t⟩
theorem c2959t_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959t.values = true := by
  decide +kernel
noncomputable def c2959 : VerifiedNonhalting4 := ⟨c2959M,
  GhostNGram.check_neverHalts c2959M c2959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2959t_closed)⟩
noncomputable def c2960M : Machine 4 := unpackMachine4 22978357207
noncomputable def c2960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0cccff0ff400000c4c32
noncomputable def c2960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2960t⟩
theorem c2960t_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960t.values = true := by
  decide +kernel
noncomputable def c2960 : VerifiedNonhalting4 := ⟨c2960M,
  GhostNGram.check_neverHalts c2960M c2960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2960t_closed)⟩
noncomputable def c2961M : Machine 4 := unpackMachine4 22978373227
noncomputable def c2961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd00c433133f40cc00003c000303cc
noncomputable def c2961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3ffc3330c8cf23fcbc3f
noncomputable def c2961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2961tl c2961tr
noncomputable def c2961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2961t⟩
theorem c2961tl_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tl.values = true := by
  decide +kernel
theorem c2961tr_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tr.values = true := by
  decide +kernel
theorem c2961t_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2961tl c2961tr (by decide +kernel) c2961tl_closed c2961tr_closed
noncomputable def c2961 : VerifiedNonhalting4 := ⟨c2961M,
  GhostNGram.check_neverHalts c2961M c2961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2961t_closed)⟩
noncomputable def c2962M : Machine 4 := unpackMachine4 22978373247
noncomputable def c2962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fd33f403100003c00f30331
noncomputable def c2962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3ffc3330c8cf23fcbc3f
noncomputable def c2962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2962tl c2962tr
noncomputable def c2962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2962t⟩
theorem c2962tl_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tl.values = true := by
  decide +kernel
theorem c2962tr_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tr.values = true := by
  decide +kernel
theorem c2962t_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2962tl c2962tr (by decide +kernel) c2962tl_closed c2962tr_closed
noncomputable def c2962 : VerifiedNonhalting4 := ⟨c2962M,
  GhostNGram.check_neverHalts c2962M c2962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2962t_closed)⟩
noncomputable def c2963M : Machine 4 := unpackMachine4 22978373327
noncomputable def c2963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc8cfd0ff4ffd0f3003100003000f00331
noncomputable def c2963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff3cfff33fcbc33fccfc3f
noncomputable def c2963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2963tl c2963tr
noncomputable def c2963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2963t⟩
theorem c2963tl_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963tl.values = true := by
  decide +kernel
theorem c2963tr_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963tr.values = true := by
  decide +kernel
theorem c2963t_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2963tl c2963tr (by decide +kernel) c2963tl_closed c2963tr_closed
noncomputable def c2963 : VerifiedNonhalting4 := ⟨c2963M,
  GhostNGram.check_neverHalts c2963M c2963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2963t_closed)⟩
noncomputable def c2964M : Machine 4 := unpackMachine4 22978373347
noncomputable def c2964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3ffc3333c8ff2f0fcffd33f43fd00c40000f003cc0cc4c32
noncomputable def c2964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2964t⟩
theorem c2964t_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964t.values = true := by
  decide +kernel
noncomputable def c2964 : VerifiedNonhalting4 := ⟨c2964M,
  GhostNGram.check_neverHalts c2964M c2964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2964t_closed)⟩
noncomputable def c2965M : Machine 4 := unpackMachine4 22978373387
noncomputable def c2965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff23ff4c323cc833133f43cc00003c000c43fd
noncomputable def c2965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fc3f3ffcc0f30ccff33f3cfc3f
noncomputable def c2965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2965tl c2965tr
noncomputable def c2965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2965t⟩
theorem c2965tl_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965tl.values = true := by
  decide +kernel
theorem c2965tr_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965tr.values = true := by
  decide +kernel
theorem c2965t_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2965tl c2965tr (by decide +kernel) c2965tl_closed c2965tr_closed
noncomputable def c2965 : VerifiedNonhalting4 := ⟨c2965M,
  GhostNGram.check_neverHalts c2965M c2965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2965t_closed)⟩
noncomputable def c2966M : Machine 4 := unpackMachine4 22978373427
noncomputable def c2966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc4c3dfff03fc3ff003133f3c3c03f03c00003c0030f3cfc
noncomputable def c2966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f3fcbc3333ffffd30c83fd33f7cfd3ff4cf2
noncomputable def c2966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2966tl c2966tr
noncomputable def c2966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2966t⟩
theorem c2966tl_closed : every (GhostNGram.checkLocal c2966M c2966S 1) c2966tl.values = true := by
  decide +kernel
theorem c2966tr_closed : every (GhostNGram.checkLocal c2966M c2966S 1) c2966tr.values = true := by
  decide +kernel
theorem c2966t_closed : every (GhostNGram.checkLocal c2966M c2966S 1) c2966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2966tl c2966tr (by decide +kernel) c2966tl_closed c2966tr_closed
noncomputable def c2966 : VerifiedNonhalting4 := ⟨c2966M,
  GhostNGram.check_neverHalts c2966M c2966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2966t_closed)⟩
noncomputable def c2967M : Machine 4 := unpackMachine4 22978373447
noncomputable def c2967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3ffc3333c8ff2f0fcffd33f43fd00c40000f003fc0cc4c32
noncomputable def c2967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2967t⟩
theorem c2967t_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967t.values = true := by
  decide +kernel
noncomputable def c2967 : VerifiedNonhalting4 := ⟨c2967M,
  GhostNGram.check_neverHalts c2967M c2967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2967t_closed)⟩
noncomputable def c2968M : Machine 4 := unpackMachine4 22978373487
noncomputable def c2968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfd0ff403100003c00ff0331
noncomputable def c2968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f33c8ff2f0cccff
noncomputable def c2968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2968tl c2968tr
noncomputable def c2968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2968t⟩
theorem c2968tl_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968tl.values = true := by
  decide +kernel
theorem c2968tr_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968tr.values = true := by
  decide +kernel
theorem c2968t_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2968tl c2968tr (by decide +kernel) c2968tl_closed c2968tr_closed
noncomputable def c2968 : VerifiedNonhalting4 := ⟨c2968M,
  GhostNGram.check_neverHalts c2968M c2968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2968t_closed)⟩
noncomputable def c2969M : Machine 4 := unpackMachine4 22978373527
noncomputable def c2969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3ffc3333c8ff2f0fcffd33f43fd00c40000f003fc0cc4c32
noncomputable def c2969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2969t⟩
theorem c2969t_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969t.values = true := by
  decide +kernel
noncomputable def c2969 : VerifiedNonhalting4 := ⟨c2969M,
  GhostNGram.check_neverHalts c2969M c2969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2969t_closed)⟩
noncomputable def c2970M : Machine 4 := unpackMachine4 22978373567
noncomputable def c2970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233f43fd3ff403100003c00ff0331
noncomputable def c2970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0fc8ff2f0cccff
noncomputable def c2970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2970tl c2970tr
noncomputable def c2970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2970t⟩
theorem c2970tl_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970tl.values = true := by
  decide +kernel
theorem c2970tr_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970tr.values = true := by
  decide +kernel
theorem c2970t_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2970tl c2970tr (by decide +kernel) c2970tl_closed c2970tr_closed
noncomputable def c2970 : VerifiedNonhalting4 := ⟨c2970M,
  GhostNGram.check_neverHalts c2970M c2970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2970t_closed)⟩
noncomputable def c2971M : Machine 4 := unpackMachine4 22978373587
noncomputable def c2971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfd0ff403100003c00ff0331
noncomputable def c2971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3fc3f333c8ff2f0cfc3f
noncomputable def c2971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2971tl c2971tr
noncomputable def c2971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2971t⟩
theorem c2971tl_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971tl.values = true := by
  decide +kernel
theorem c2971tr_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971tr.values = true := by
  decide +kernel
theorem c2971t_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2971tl c2971tr (by decide +kernel) c2971tl_closed c2971tr_closed
noncomputable def c2971 : VerifiedNonhalting4 := ⟨c2971M,
  GhostNGram.check_neverHalts c2971M c2971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2971t_closed)⟩
noncomputable def c2972M : Machine 4 := unpackMachine4 22978389207
noncomputable def c2972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fcc3200000310ff43f2
noncomputable def c2972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2972t⟩
theorem c2972t_closed : every (GhostNGram.checkLocal c2972M c2972S 1) c2972t.values = true := by
  decide +kernel
noncomputable def c2972 : VerifiedNonhalting4 := ⟨c2972M,
  GhostNGram.check_neverHalts c2972M c2972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2972t_closed)⟩
noncomputable def c2973M : Machine 4 := unpackMachine4 22978397207
noncomputable def c2973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0cc3f30ff400000c4c32
noncomputable def c2973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2973t⟩
theorem c2973t_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973t.values = true := by
  decide +kernel
noncomputable def c2973 : VerifiedNonhalting4 := ⟨c2973M,
  GhostNGram.check_neverHalts c2973M c2973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2973t_closed)⟩
noncomputable def c2974M : Machine 4 := unpackMachine4 24261445327
noncomputable def c2974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff33cc803130c80cc00003000f303ce
noncomputable def c2974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2974t⟩
theorem c2974t_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974t.values = true := by
  decide +kernel
noncomputable def c2974 : VerifiedNonhalting4 := ⟨c2974M,
  GhostNGram.check_neverHalts c2974M c2974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2974t_closed)⟩
noncomputable def c2975M : Machine 4 := unpackMachine4 24264693207
noncomputable def c2975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff33cc83cd30c8031000030003343ce
noncomputable def c2975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2975t⟩
theorem c2975t_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975t.values = true := by
  decide +kernel
noncomputable def c2975 : VerifiedNonhalting4 := ⟨c2975M,
  GhostNGram.check_neverHalts c2975M c2975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2975t_closed)⟩
noncomputable def c2976M : Machine 4 := unpackMachine4 24264773207
noncomputable def c2976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc320ff73fd03f433dccf70fd0cc4fc000c4cc000000c00f0303d
noncomputable def c2976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffff3f0fccfffcccfcef0cccce33c8ff20f3bcf3
noncomputable def c2976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2976tl c2976tr
noncomputable def c2976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2976t⟩
theorem c2976tl_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tl.values = true := by
  decide +kernel
theorem c2976tr_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tr.values = true := by
  decide +kernel
theorem c2976t_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2976tl c2976tr (by decide +kernel) c2976tl_closed c2976tr_closed
noncomputable def c2976 : VerifiedNonhalting4 := ⟨c2976M,
  GhostNGram.check_neverHalts c2976M c2976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2976t_closed)⟩
noncomputable def c2977M : Machine 4 := unpackMachine4 24277445207
noncomputable def c2977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccfcf3ffccf320f38031000030030cbc33
noncomputable def c2977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2977t⟩
theorem c2977t_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977t.values = true := by
  decide +kernel
noncomputable def c2977 : VerifiedNonhalting4 := ⟨c2977M,
  GhostNGram.check_neverHalts c2977M c2977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2977t_closed)⟩
noncomputable def c2978M : Machine 4 := unpackMachine4 24280693207
noncomputable def c2978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf38cf23fc8cce0c34c3200000310cc4f32
noncomputable def c2978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffffcfc3ff0cff33f3cff3f
noncomputable def c2978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2978tl c2978tr
noncomputable def c2978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2978t⟩
theorem c2978tl_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978tl.values = true := by
  decide +kernel
theorem c2978tr_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978tr.values = true := by
  decide +kernel
theorem c2978t_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2978tl c2978tr (by decide +kernel) c2978tl_closed c2978tr_closed
noncomputable def c2978 : VerifiedNonhalting4 := ⟨c2978M,
  GhostNGram.check_neverHalts c2978M c2978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2978t_closed)⟩
noncomputable def c2979M : Machine 4 := unpackMachine4 24280773207
noncomputable def c2979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0f38f3233c8ff20cc433d00000c000c4c32
noncomputable def c2979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffffcfc3ff0cff33f3cff3f
noncomputable def c2979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2979tl c2979tr
noncomputable def c2979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2979t⟩
theorem c2979tl_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979tl.values = true := by
  decide +kernel
theorem c2979tr_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979tr.values = true := by
  decide +kernel
theorem c2979t_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2979tl c2979tr (by decide +kernel) c2979tl_closed c2979tr_closed
noncomputable def c2979 : VerifiedNonhalting4 := ⟨c2979M,
  GhostNGram.check_neverHalts c2979M c2979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2979t_closed)⟩
noncomputable def c2980M : Machine 4 := unpackMachine4 24293445327
noncomputable def c2980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff33cc803130c8ccc000030c3f303fe
noncomputable def c2980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2980t⟩
theorem c2980t_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980t.values = true := by
  decide +kernel
noncomputable def c2980 : VerifiedNonhalting4 := ⟨c2980M,
  GhostNGram.check_neverHalts c2980M c2980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2980t_closed)⟩
noncomputable def c2981M : Machine 4 := unpackMachine4 24293445527
noncomputable def c2981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4ffcfff003133f3cfc00003c0f0f03fc
noncomputable def c2981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3f33ffcff0ff8ffe33c8ff233fbc33
noncomputable def c2981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2981tl c2981tr
noncomputable def c2981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2981t⟩
theorem c2981tl_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981tl.values = true := by
  decide +kernel
theorem c2981tr_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981tr.values = true := by
  decide +kernel
theorem c2981t_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2981tl c2981tr (by decide +kernel) c2981tl_closed c2981tr_closed
noncomputable def c2981 : VerifiedNonhalting4 := ⟨c2981M,
  GhostNGram.check_neverHalts c2981M c2981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2981t_closed)⟩
noncomputable def c2982M : Machine 4 := unpackMachine4 24309445227
noncomputable def c2982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf200c433130c80cc00003c000303cc
noncomputable def c2982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3ffc3333f83fe3ffbc3f
noncomputable def c2982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2982tl c2982tr
noncomputable def c2982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2982t⟩
theorem c2982tl_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tl.values = true := by
  decide +kernel
theorem c2982tr_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tr.values = true := by
  decide +kernel
theorem c2982t_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2982tl c2982tr (by decide +kernel) c2982tl_closed c2982tr_closed
noncomputable def c2982 : VerifiedNonhalting4 := ⟨c2982M,
  GhostNGram.check_neverHalts c2982M c2982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2982t_closed)⟩
noncomputable def c2983M : Machine 4 := unpackMachine4 24309445267
noncomputable def c2983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c3233c803100003c00f30331
noncomputable def c2983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3ffc3333f83fe3ffbc3f
noncomputable def c2983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2983tl c2983tr
noncomputable def c2983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2983t⟩
theorem c2983tl_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983tl.values = true := by
  decide +kernel
theorem c2983tr_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983tr.values = true := by
  decide +kernel
theorem c2983t_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2983tl c2983tr (by decide +kernel) c2983tl_closed c2983tr_closed
noncomputable def c2983 : VerifiedNonhalting4 := ⟨c2983M,
  GhostNGram.check_neverHalts c2983M c2983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2983t_closed)⟩
noncomputable def c2984M : Machine 4 := unpackMachine4 24309445287
noncomputable def c2984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cf20fc8ff200c433100003c00f30c32
noncomputable def c2984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff3ffbc33f0fccff
noncomputable def c2984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2984tl c2984tr
noncomputable def c2984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2984t⟩
theorem c2984tl_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tl.values = true := by
  decide +kernel
theorem c2984tr_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tr.values = true := by
  decide +kernel
theorem c2984t_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2984tl c2984tr (by decide +kernel) c2984tl_closed c2984tr_closed
noncomputable def c2984 : VerifiedNonhalting4 := ⟨c2984M,
  GhostNGram.check_neverHalts c2984M c2984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2984t_closed)⟩
noncomputable def c2985M : Machine 4 := unpackMachine4 24309445327
noncomputable def c2985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff233f8c323cc8cf20f3003100003000f00331
noncomputable def c2985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff3cfff33ffbc33fccfc3f
noncomputable def c2985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2985tl c2985tr
noncomputable def c2985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2985t⟩
theorem c2985tl_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tl.values = true := by
  decide +kernel
theorem c2985tr_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tr.values = true := by
  decide +kernel
theorem c2985t_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2985tl c2985tr (by decide +kernel) c2985tl_closed c2985tr_closed
noncomputable def c2985 : VerifiedNonhalting4 := ⟨c2985M,
  GhostNGram.check_neverHalts c2985M c2985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2985t_closed)⟩
noncomputable def c2986M : Machine 4 := unpackMachine4 24309445347
noncomputable def c2986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3ffc330ff8ffef0fcff230c8cf200c40000f003cc0cc4cfe
noncomputable def c2986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2986t⟩
theorem c2986t_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986t.values = true := by
  decide +kernel
noncomputable def c2986 : VerifiedNonhalting4 := ⟨c2986M,
  GhostNGram.check_neverHalts c2986M c2986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2986t_closed)⟩
noncomputable def c2987M : Machine 4 := unpackMachine4 24309445367
noncomputable def c2987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff233f833233c83f200c433100003c00f30c32
noncomputable def c2987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3fcfc3f3ffbc3333cccff
noncomputable def c2987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2987tl c2987tr
noncomputable def c2987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2987t⟩
theorem c2987tl_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987tl.values = true := by
  decide +kernel
theorem c2987tr_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987tr.values = true := by
  decide +kernel
theorem c2987t_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2987tl c2987tr (by decide +kernel) c2987tl_closed c2987tr_closed
noncomputable def c2987 : VerifiedNonhalting4 := ⟨c2987M,
  GhostNGram.check_neverHalts c2987M c2987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2987t_closed)⟩
noncomputable def c2988M : Machine 4 := unpackMachine4 24309445387
noncomputable def c2988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8ffe33c8ff233f833130c83cc00003c000c4f32
noncomputable def c2988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fc3f3ffcc0f30ccff33f3cfc3f
noncomputable def c2988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2988tl c2988tr
noncomputable def c2988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2988t⟩
theorem c2988tl_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988tl.values = true := by
  decide +kernel
theorem c2988tr_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988tr.values = true := by
  decide +kernel
theorem c2988t_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2988tl c2988tr (by decide +kernel) c2988tl_closed c2988tr_closed
noncomputable def c2988 : VerifiedNonhalting4 := ⟨c2988M,
  GhostNGram.check_neverHalts c2988M c2988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2988t_closed)⟩
noncomputable def c2989M : Machine 4 := unpackMachine4 24309445467
noncomputable def c2989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3ffc330ff8ffef0fcff230c8cf200c40000f003fc0cc4cfe
noncomputable def c2989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2989t⟩
theorem c2989t_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989t.values = true := by
  decide +kernel
noncomputable def c2989 : VerifiedNonhalting4 := ⟨c2989M,
  GhostNGram.check_neverHalts c2989M c2989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2989t_closed)⟩
noncomputable def c2990M : Machine 4 := unpackMachine4 24309445487
noncomputable def c2990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c3233c803100003c00ff0331
noncomputable def c2990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c2990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2990tl c2990tr
noncomputable def c2990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2990t⟩
theorem c2990tl_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tl.values = true := by
  decide +kernel
theorem c2990tr_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tr.values = true := by
  decide +kernel
theorem c2990t_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2990tl c2990tr (by decide +kernel) c2990tl_closed c2990tr_closed
noncomputable def c2990 : VerifiedNonhalting4 := ⟨c2990M,
  GhostNGram.check_neverHalts c2990M c2990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2990t_closed)⟩
noncomputable def c2991M : Machine 4 := unpackMachine4 24309445527
noncomputable def c2991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3ffc330ff8ffef0fcff230c8cf200c40000f003fc0cc4cfe
noncomputable def c2991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2991t⟩
theorem c2991t_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991t.values = true := by
  decide +kernel
noncomputable def c2991 : VerifiedNonhalting4 := ⟨c2991M,
  GhostNGram.check_neverHalts c2991M c2991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2991t_closed)⟩
noncomputable def c2992M : Machine 4 := unpackMachine4 24309445547
noncomputable def c2992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83f130c803100003c00ff0331
noncomputable def c2992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3ffc3333f83fe3ffbc3f
noncomputable def c2992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2992tl c2992tr
noncomputable def c2992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2992t⟩
theorem c2992tl_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992tl.values = true := by
  decide +kernel
theorem c2992tr_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992tr.values = true := by
  decide +kernel
theorem c2992t_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2992tl c2992tr (by decide +kernel) c2992tl_closed c2992tr_closed
noncomputable def c2992 : VerifiedNonhalting4 := ⟨c2992M,
  GhostNGram.check_neverHalts c2992M c2992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2992t_closed)⟩
noncomputable def c2993M : Machine 4 := unpackMachine4 24309445567
noncomputable def c2993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8cf20fc803100003c00ff0331
noncomputable def c2993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c2993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2993tl c2993tr
noncomputable def c2993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2993t⟩
theorem c2993tl_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993tl.values = true := by
  decide +kernel
theorem c2993tr_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993tr.values = true := by
  decide +kernel
theorem c2993t_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2993tl c2993tr (by decide +kernel) c2993tl_closed c2993tr_closed
noncomputable def c2993 : VerifiedNonhalting4 := ⟨c2993M,
  GhostNGram.check_neverHalts c2993M c2993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2993t_closed)⟩
noncomputable def c2994M : Machine 4 := unpackMachine4 24309445587
noncomputable def c2994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c3233c803100003c00ff0331
noncomputable def c2994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3fc3f30ff8ffef0cfc3f
noncomputable def c2994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2994tl c2994tr
noncomputable def c2994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2994t⟩
theorem c2994tl_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tl.values = true := by
  decide +kernel
theorem c2994tr_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tr.values = true := by
  decide +kernel
theorem c2994t_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2994tl c2994tr (by decide +kernel) c2994tl_closed c2994tr_closed
noncomputable def c2994 : VerifiedNonhalting4 := ⟨c2994M,
  GhostNGram.check_neverHalts c2994M c2994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2994t_closed)⟩
noncomputable def c2995M : Machine 4 := unpackMachine4 24312693207
noncomputable def c2995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffff333fff333ffbc33f3cccfe30c8f320fc40000c000310f343fe
noncomputable def c2995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2995t⟩
theorem c2995t_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995t.values = true := by
  decide +kernel
noncomputable def c2995 : VerifiedNonhalting4 := ⟨c2995M,
  GhostNGram.check_neverHalts c2995M c2995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2995t_closed)⟩
noncomputable def c2996M : Machine 4 := unpackMachine4 24312773207
noncomputable def c2996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83fd30c833100003c000c43f1
noncomputable def c2996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3ffc3333f83fe3ffbc3f
noncomputable def c2996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2996tl c2996tr
noncomputable def c2996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2996t⟩
theorem c2996tl_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996tl.values = true := by
  decide +kernel
theorem c2996tr_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996tr.values = true := by
  decide +kernel
theorem c2996t_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2996tl c2996tr (by decide +kernel) c2996tl_closed c2996tr_closed
noncomputable def c2996 : VerifiedNonhalting4 := ⟨c2996M,
  GhostNGram.check_neverHalts c2996M c2996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2996t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
