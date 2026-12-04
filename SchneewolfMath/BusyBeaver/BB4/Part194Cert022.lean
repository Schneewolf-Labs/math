import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c2259M : Machine 4 := unpackMachine4 1285239237
noncomputable def c2259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f133c7cf103330cc00c303000300f1
noncomputable def c2259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fcf38fceff3bff20fcb3f23fc83ce
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2259t⟩
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tl.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tr.values = true := by
  decide +kernel
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 1285239277
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4cf1f3c4cfdc3300f100c303003330f1
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fcf38fceff3800ecfc8ff2ffc83ce
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 1285239297
noncomputable def c2261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4cf1f3c4cfdc3300f100c303003330f1
noncomputable def c2261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3f3bfce003c3cecfc8ff2ffcb3ce
noncomputable def c2261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2261tl c2261tr
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2261t⟩
theorem c2261tl_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tl.values = true := by
  decide +kernel
theorem c2261tr_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tr.values = true := by
  decide +kernel
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2261tl c2261tr (by decide +kernel) c2261tl_closed c2261tr_closed
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 1285239337
noncomputable def c2262tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c2262tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43cccf300cccfc300ccc330cc
noncomputable def c2262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12528) c2262tll c2262tlr
noncomputable def c2262trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbcfd3ff40fdf3c4ff1ffc4cfd
noncomputable def c2262trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f3f3bfce303cf0f
noncomputable def c2262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2262trl c2262trr
noncomputable def c2262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2262tl c2262tr
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2262t⟩
theorem c2262tll_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tll.values = true := by
  decide +kernel
theorem c2262tlr_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tlr.values = true := by
  decide +kernel
theorem c2262tl_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12528) c2262tll c2262tlr (by decide +kernel) c2262tll_closed c2262tlr_closed
theorem c2262trl_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262trl.values = true := by
  decide +kernel
theorem c2262trr_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262trr.values = true := by
  decide +kernel
theorem c2262tr_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2262trl c2262trr (by decide +kernel) c2262trl_closed c2262trr_closed
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2262tl c2262tr (by decide +kernel) c2262tl_closed c2262tr_closed
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 1285239377
noncomputable def c2263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cfceff383f23ccbf320f38cfd33c7cf1c330030c0c00cc03c4332
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2263t⟩
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  decide +kernel
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 1285239437
noncomputable def c2264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf130f00fc00c3030f0c30fc
noncomputable def c2264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f3ce3f3bfce3fcbff2f3f43f2cfc83ce
noncomputable def c2264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2264tl c2264tr
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2264t⟩
theorem c2264tl_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tl.values = true := by
  decide +kernel
theorem c2264tr_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tr.values = true := by
  decide +kernel
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2264tl c2264tr (by decide +kernel) c2264tl_closed c2264tr_closed
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 1285239477
noncomputable def c2265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4cf1f3c4cfdc3f00f100c303003f30f1
noncomputable def c2265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fcf38fceff38c0ecfc8ff2ffc83ce
noncomputable def c2265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2265tl c2265tr
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2265t⟩
theorem c2265tl_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tl.values = true := by
  decide +kernel
theorem c2265tr_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tr.values = true := by
  decide +kernel
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2265tl c2265tr (by decide +kernel) c2265tl_closed c2265tr_closed
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 1285239497
noncomputable def c2266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4cf1f3c4cfdc3f00f100c303003f30f1
noncomputable def c2266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3f3bfce303c3cecfc8ff2ffcb3ce
noncomputable def c2266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2266tl c2266tr
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2266t⟩
theorem c2266tl_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tl.values = true := by
  decide +kernel
theorem c2266tr_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tr.values = true := by
  decide +kernel
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2266tl c2266tr (by decide +kernel) c2266tl_closed c2266tr_closed
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 1285239537
noncomputable def c2267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf10ff00fcc3f33fcffc03f03fc0cf000c3030f3c303c
noncomputable def c2267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333ffcef03fccf0f3bffd0fc83fd0fc4cfd3ff4fce
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2267t⟩
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tl.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tr.values = true := by
  decide +kernel
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 1285239557
noncomputable def c2268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc73fc03c4cf103f30fc00c3030c0f03fc
noncomputable def c2268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ffcef03fccf0fc83ceffc4cfd3ff4fce
noncomputable def c2268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2268tl c2268tr
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2268t⟩
theorem c2268tl_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tl.values = true := by
  decide +kernel
theorem c2268tr_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tr.values = true := by
  decide +kernel
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2268tl c2268tr (by decide +kernel) c2268tl_closed c2268tr_closed
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 1285239577
noncomputable def c2269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cfceff3bff20fc8ff20f38cfd33c7cf1c3f0030c0c00fc03c7cfd
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2269t⟩
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  decide +kernel
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 1288439217
noncomputable def c2270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdc3c4cf100c303003c7cf1
noncomputable def c2270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3f3bfce303c3cecfc8ff2ffcb3ce
noncomputable def c2270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2270tl c2270tr
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2270t⟩
theorem c2270tl_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tl.values = true := by
  decide +kernel
theorem c2270tr_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tr.values = true := by
  decide +kernel
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2270tl c2270tr (by decide +kernel) c2270tl_closed c2270tr_closed
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 1291639217
noncomputable def c2271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x320fcbcf133f7cfd03c70f100c303030c4cf1
noncomputable def c2271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f3ce3f3bfce033b0ce3fcbff200383ce
noncomputable def c2271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2271tl c2271tr
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2271t⟩
theorem c2271tl_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tl.values = true := by
  decide +kernel
theorem c2271tr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tr.values = true := by
  decide +kernel
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2271tl c2271tr (by decide +kernel) c2271tl_closed c2271tr_closed
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 1294839237
noncomputable def c2272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbcf133f7cfd03c70f100c30300030cf1
noncomputable def c2272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfff3bc0f033f3ce3fcbff20f38fce
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2272t⟩
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tl.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tr.values = true := by
  decide +kernel
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 1294839277
noncomputable def c2273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc83f2f3c4cfdf3f40f1c3c400c00c303030c4cf1
noncomputable def c2273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfff3800ff03c3cecf380ce3fcbff2c338fce
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2273t⟩
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tl.values = true := by
  decide +kernel
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tr.values = true := by
  decide +kernel
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 1294839337
noncomputable def c2274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbcf133f7cfd03c70f100c30300030cf1
noncomputable def c2274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfff3bc0f033f3ce3fcbff20f38fce
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2274t⟩
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tl.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tr.values = true := by
  decide +kernel
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 1294839377
noncomputable def c2275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320fcbcfdf3c4cfd00c80f1c3c400c00c303030c4cf1
noncomputable def c2275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfff3800ff03c3cecf380ce3fcbff2c338fce
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2275t⟩
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tl.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tr.values = true := by
  decide +kernel
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 1294839437
noncomputable def c2276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf3c40fdc3f40f1c3c4c3000c303000f0cf1
noncomputable def c2276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33ffce303fc0f0f3b3cecfc8ff2ffc8fce
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2276t⟩
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tl.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tr.values = true := by
  decide +kernel
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 1294839457
noncomputable def c2277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2f3c4cfdf3f40f1c3c403c00c303030c4cf1
noncomputable def c2277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33ffce003fc0f0f3b3ceffc80cec338fce
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2277t⟩
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tl.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tr.values = true := by
  decide +kernel
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 1294839477
noncomputable def c2278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83f2f3c4cfdf3f40f1c3c403c00c3030f0c4cf1
noncomputable def c2278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfff3b00ff03c3cecf38cce3fcbff2f338fce
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2278t⟩
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  decide +kernel
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 1294839537
noncomputable def c2279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff000f03f0cfc0ff0c3c0cf000c303003c3cf0
noncomputable def c2279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc4cf1f3c43f1cff00f103f30fc0ff30f1
noncomputable def c2279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c2279tll c2279tlr
noncomputable def c2279trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff20f383f2cfc8ff2cff4ffd33f7cfd0ff7ffd
noncomputable def c2279trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cf3f3bfcef03cccf
noncomputable def c2279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2279trl c2279trr
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2279t⟩
theorem c2279tll_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tll.values = true := by
  decide +kernel
theorem c2279tlr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tlr.values = true := by
  decide +kernel
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c2279tll c2279tlr (by decide +kernel) c2279tll_closed c2279tlr_closed
theorem c2279trl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279trl.values = true := by
  decide +kernel
theorem c2279trr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279trr.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2279trl c2279trr (by decide +kernel) c2279trl_closed c2279trr_closed
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 1294839557
noncomputable def c2280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbcf133f7cfd03c70f100c303000f0cf1
noncomputable def c2280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfff3bc0f033f3ce3fcbff20f38fce
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2280t⟩
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tl.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tr.values = true := by
  decide +kernel
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 1301239237
noncomputable def c2281tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3300cc3c03f0cfc0f30fcc033000c3030ccc00f0
noncomputable def c2281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c73cc03c70f103330cccc30f0cfc303cc
noncomputable def c2281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2281tll c2281tlr
noncomputable def c2281trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcbcfd3ff7ffd03f70fdcfc4ff1ffc4cfd
noncomputable def c2281trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0f3f3bfceffc83cecf38c0f
noncomputable def c2281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2281trl c2281trr
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2281t⟩
theorem c2281tll_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tll.values = true := by
  decide +kernel
theorem c2281tlr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tlr.values = true := by
  decide +kernel
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2281tll c2281tlr (by decide +kernel) c2281tll_closed c2281tlr_closed
theorem c2281trl_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281trl.values = true := by
  decide +kernel
theorem c2281trr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281trr.values = true := by
  decide +kernel
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2281trl c2281trr (by decide +kernel) c2281trl_closed c2281trr_closed
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 1301239277
noncomputable def c2282t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00f0c3f403f20cf3800f1000c3c03003c30f0f1
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2282t⟩
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282t.values = true := by
  decide +kernel
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 1301239337
noncomputable def c2283tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0ccc0f30fcc3c3000c303030c0330
noncomputable def c2283tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cccc30f0cfc33c0c003300c303030c
noncomputable def c2283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c2283tll c2283tlr
noncomputable def c2283trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03f4cfdf3f4ff103c4cf1f3c7ff1
noncomputable def c2283trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f0f38fceff3bc0f
noncomputable def c2283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2283trl c2283trr
noncomputable def c2283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2283tl c2283tr
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2283t⟩
theorem c2283tll_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tll.values = true := by
  decide +kernel
theorem c2283tlr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tlr.values = true := by
  decide +kernel
theorem c2283tl_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c2283tll c2283tlr (by decide +kernel) c2283tll_closed c2283tlr_closed
theorem c2283trl_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283trl.values = true := by
  decide +kernel
theorem c2283trr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283trr.values = true := by
  decide +kernel
theorem c2283tr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2283trl c2283trr (by decide +kernel) c2283trl_closed c2283trr_closed
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2283tl c2283tr (by decide +kernel) c2283tl_closed c2283tr_closed
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 1301239377
noncomputable def c2284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0c3000cc030c0cccc30f000c30300cc33f0
noncomputable def c2284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4f31fcc40f1cf30c313c33f0cc333c31
noncomputable def c2284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c2284tll c2284tlr
noncomputable def c2284trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe3038f32fcc83f200c8c32ffc4cfd3ff7c32
noncomputable def c2284trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf0f38fce0338ccef33bfce
noncomputable def c2284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2284trl c2284trr
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2284t⟩
theorem c2284tll_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tll.values = true := by
  decide +kernel
theorem c2284tlr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tlr.values = true := by
  decide +kernel
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c2284tll c2284tlr (by decide +kernel) c2284tll_closed c2284tlr_closed
theorem c2284trl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284trl.values = true := by
  decide +kernel
theorem c2284trr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284trr.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2284trl c2284trr (by decide +kernel) c2284trl_closed c2284trr_closed
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 1301239437
noncomputable def c2285tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f3c30f033c33f03cc0330ccc0c3000c3030f0c3f30
noncomputable def c2285tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c73fc33f3cfc3ff0f3cfcf033c30f3c3cccf30fc
noncomputable def c2285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c2285tll c2285tlr
noncomputable def c2285trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f23ff43fdcff7ffd33f40fdc3f4ff133c7cf1ffc7cfd
noncomputable def c2285trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3c3ff0ff33ffce303f3ceffc83ce3f3bc0f
noncomputable def c2285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2285trl c2285trr
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2285t⟩
theorem c2285tll_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tll.values = true := by
  decide +kernel
theorem c2285tlr_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tlr.values = true := by
  decide +kernel
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c2285tll c2285tlr (by decide +kernel) c2285tll_closed c2285tlr_closed
theorem c2285trl_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285trl.values = true := by
  decide +kernel
theorem c2285trr_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285trr.values = true := by
  decide +kernel
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2285trl c2285trr (by decide +kernel) c2285trl_closed c2285trr_closed
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 1301239457
noncomputable def c2286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc400f13c3c40cf1f0fc3cff0000c3c03003cc00f3c
noncomputable def c2286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0f03f383fce3c03c03f23ffc430fd0f3f433ce
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2286t⟩
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tl.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tr.values = true := by
  decide +kernel
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 1301239477
noncomputable def c2287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f400f13c3c7f0f10fcf0ff3c000c3c03003cf3ff3c
noncomputable def c2287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03cf3cefcf38f00f3cfcbf3f2fc3f403f20cfc833ce
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2287t⟩
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287tl.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287tr.values = true := by
  decide +kernel
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 1301239537
noncomputable def c2288tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f03fc0cf0f3c03f0ccc00f000c30300cc30f0
noncomputable def c2288tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfc3cf3f3cc0f033cccf00fc
noncomputable def c2288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c2288tll c2288tlr
noncomputable def c2288trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff4ff1ffc4cfd33c7cf13ff3ffc03c43f1
noncomputable def c2288trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfff3bc0f0fc83ce3f3bf0f
noncomputable def c2288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2288trl c2288trr
noncomputable def c2288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2288tl c2288tr
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2288t⟩
theorem c2288tll_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tll.values = true := by
  decide +kernel
theorem c2288tlr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tlr.values = true := by
  decide +kernel
theorem c2288tl_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c2288tll c2288tlr (by decide +kernel) c2288tll_closed c2288tlr_closed
theorem c2288trl_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288trl.values = true := by
  decide +kernel
theorem c2288trr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288trr.values = true := by
  decide +kernel
theorem c2288tr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2288trl c2288trr (by decide +kernel) c2288trl_closed c2288trr_closed
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2288tl c2288tr (by decide +kernel) c2288tl_closed c2288tr_closed
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 1301239557
noncomputable def c2289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c40f133c70fc3cf3f3ccff033ccfc303cccc0030c0c0330c3c333c
noncomputable def c2289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccff03ffce303cf0f0f38ffd0fc8cfdffc40fdf3f4fce
noncomputable def c2289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2289tl c2289tr
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2289t⟩
theorem c2289tl_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tl.values = true := by
  decide +kernel
theorem c2289tr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tr.values = true := by
  decide +kernel
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2289tl c2289tr (by decide +kernel) c2289tl_closed c2289tr_closed
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 1432439217
noncomputable def c2290tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1d6c9b2705705b26c9c15c16000ea840000eac79d01d6000ea85f058003aa1000ec9b1654000326c281000e000d6560b4000018000000000600eb400001800000000ca04000326c79d
noncomputable def c2290tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3e0000d754000006538203e03ab1734eb80eac5cd82e03ab17360b800035d582e0c9b17340078eac9c13ae0c9b17357058eac9c1001ec9b27040758eac9c17c163ab27040f8326c5cd
noncomputable def c2290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2131833047489) c2290tll c2290tlr
noncomputable def c2290trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1364d8f8000559363e82e001d58b8003807562e3ae001d58b80f8007562e82e1564d8b8003d59362e3ae1564d8ba0b84d9362e000f364d8b8eb84d9362e03e1364d8b80f8559362e
noncomputable def c2290trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f058075833001e01d60cc007d5938335c17564e0cdf05d5938335c1601d60cdf05cd93833001f364e0cc075cd938335c16000103df05800040f5c17364e0cc075d593833
noncomputable def c2290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31541167119) c2290trl c2290trr
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81286018) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d6ac9cd931d58c9b00018000), (unpackWindows 9 3 5 0x1f082e075c0007be0b5c1603ac0038000), c2290t⟩
theorem c2290tll_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290tll.values = true := by
  decide +kernel
theorem c2290tlr_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290tlr.values = true := by
  decide +kernel
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2131833047489) c2290tll c2290tlr (by decide +kernel) c2290tll_closed c2290tlr_closed
theorem c2290trl_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290trl.values = true := by
  decide +kernel
theorem c2290trr_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290trr.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31541167119) c2290trl c2290trr (by decide +kernel) c2290trl_closed c2290trr_closed
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81286018) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 1496439217
noncomputable def c2291tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc403310ccc43c310c0c4f0313f0c7c3f0f03c3ccf0f0cc00030f00c3cc30f3cc3cff0
noncomputable def c2291tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00e033c803f20c3f40f3d0fcf43cfd00cf4f3f13ffc4f0f13fcc400f13f3c4333d
noncomputable def c2291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c2291tll c2291tlr
noncomputable def c2291trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f383cce30f38ccce0c3380ccef3338c0cef3c3800cef0c38cc0ef3038c30e33c3bc0ce
noncomputable def c2291trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0f3f03cf30f3ff0cf3c30ff0cf00f3f30cf0c30f30c3fce33f3bcfce0c30c33c3
noncomputable def c2291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c2291trl c2291trr
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2291t⟩
theorem c2291tll_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tll.values = true := by
  decide +kernel
theorem c2291tlr_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tlr.values = true := by
  decide +kernel
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c2291tll c2291tlr (by decide +kernel) c2291tll_closed c2291tlr_closed
theorem c2291trl_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291trl.values = true := by
  decide +kernel
theorem c2291trr_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291trr.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c2291trl c2291trr (by decide +kernel) c2291trl_closed c2291trr_closed
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 1752439217
noncomputable def c2292t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c03f20cf3833c33c3c40f3d000c3c030003c430fd
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2292t⟩
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292t.values = true := by
  decide +kernel
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 1816439217
noncomputable def c2293tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1f3fc00031030c7cf30000c3c030f30c3c3f0
noncomputable def c2293tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f40f3d0c3f4303d3f3c4fff1000f43c3d
noncomputable def c2293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2293tll c2293tlr
noncomputable def c2293trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c33ce0ff383c0e00fc8000e0c0380f0e
noncomputable def c2293trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc3cf00f3f03c33c30f00cfc033fc0c3fc3
noncomputable def c2293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c2293trl c2293trr
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2293t⟩
theorem c2293tll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tll.values = true := by
  decide +kernel
theorem c2293tlr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlr.values = true := by
  decide +kernel
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2293tll c2293tlr (by decide +kernel) c2293tll_closed c2293tlr_closed
theorem c2293trl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trl.values = true := by
  decide +kernel
theorem c2293trr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trr.values = true := by
  decide +kernel
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c2293trl c2293trr (by decide +kernel) c2293trl_closed c2293trr_closed
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 2072439217
noncomputable def c2294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f43f3d3fcf7ff3d3c3c7f0f1000c3c030003c40f3d
noncomputable def c2294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03cf3f3fcfccf00f3cf3bf3cefc3f403f20cf3833f3
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2294t⟩
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tl.values = true := by
  decide +kernel
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tr.values = true := by
  decide +kernel
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 2136439217
noncomputable def c2295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff3d0fcf4ff3dfccf4333d3ccf40f3d3c0f4f0f1fc3c7f031000c3c030003c7f03d
noncomputable def c2295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00f3cfcff3f3fc3cff0333c3cc33f33cf3bf0ce0cf3bf00efc0c803f23c33bf3ce
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2295t⟩
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tl.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tr.values = true := by
  decide +kernel
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 2456439217
noncomputable def c2296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf203cf43f3d0c3f400f1000c3c03003cc4f0f1
noncomputable def c2296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03c3ff33ffcc33f30cf380fce0ff38f3f3
noncomputable def c2296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2296tl c2296tr
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c2296t⟩
theorem c2296tl_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296tl.values = true := by
  decide +kernel
theorem c2296tr_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296tr.values = true := by
  decide +kernel
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2296tl c2296tr (by decide +kernel) c2296tl_closed c2296tr_closed
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 1307639217
noncomputable def c2297tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff10c3f433f13c3c43cf10ffc43f31003c7c3f0000c3c030f3fc030f1
noncomputable def c2297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03cff0f0cf380fce0ff380f0e033380f32030c8033200fc803ce
noncomputable def c2297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c2297tl c2297tr
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2297t⟩
theorem c2297tl_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297tl.values = true := by
  decide +kernel
theorem c2297tr_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297tr.values = true := by
  decide +kernel
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c2297tl c2297tr (by decide +kernel) c2297tl_closed c2297tr_closed
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 1310839237
noncomputable def c2298tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b35000386c002c01ef3426ab007bcd03cd4000e1b1f3500001800000000060150400001803cd400006026a8000040c
noncomputable def c2298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xecd43de77640000f79dd93cd43de77654f98003da9000e000e6566a800036a101e6000f6a66a780039b5
noncomputable def c2298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2298tll c2298tlr
noncomputable def c2298trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xecd401b5f0a7d9ef3beaa3cd401b5f080006f3b3823cfa3de67b7b3e8f799ed00000194e08079ef3beaa
noncomputable def c2298trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9f6601ed59fb350f74b3f01e601ed59c0000f74b1f9a9e01ee938079800050f53e6000143cf350f74b3f
noncomputable def c2298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940030542) c2298trl c2298trr
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955750893) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf63de40018000), (unpackWindows 11 3 5 0x1d9f4f3ecfb353e603ce6a84d4fecd479a80038000), c2298t⟩
theorem c2298tll_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tll.values = true := by
  decide +kernel
theorem c2298tlr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tlr.values = true := by
  decide +kernel
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2298tll c2298tlr (by decide +kernel) c2298tll_closed c2298tlr_closed
theorem c2298trl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298trl.values = true := by
  decide +kernel
theorem c2298trr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298trr.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940030542) c2298trl c2298trr (by decide +kernel) c2298trl_closed c2298trr_closed
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955750893) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 1310839297
noncomputable def c2299tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32817a2401deb00ef4000365ccbd0000d9716f40000180000000006010c400001803bd000006000090077ac0
noncomputable def c2299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe3bd5f772f40ef5bc97a16000df740000ef5bc97a18000ee840778003ba142de000ee84ef40ef5bc9
noncomputable def c2299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538325) c2299tll c2299tlr
noncomputable def c2299trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01de0f8ef400775b2cbd001dd6c8077deb7ca2cbf23bd5f74000006538200017adce09f97deb7ca2
noncomputable def c2299trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7e5e01dd15f2f40ef092f01de01dd15c0000ef091f7a18000103c077800040f42de000103cef40ef092f
noncomputable def c2299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2097420924990) c2299trl c2299trr
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029868312541) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bd40018000), (unpackWindows 11 3 5 0x197e4efcbf2f42de03bde863d0bcbd077a00038000), c2299t⟩
theorem c2299tll_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tll.values = true := by
  decide +kernel
theorem c2299tlr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tlr.values = true := by
  decide +kernel
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538325) c2299tll c2299tlr (by decide +kernel) c2299tll_closed c2299tlr_closed
theorem c2299trl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299trl.values = true := by
  decide +kernel
theorem c2299trr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299trr.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2097420924990) c2299trl c2299trr (by decide +kernel) c2299trl_closed c2299trr_closed
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029868312541) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 1310839337
noncomputable def c2300tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc3c0f000fc0f330000c3c0303c0c0ff30
noncomputable def c2300tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc400f13c3c7c3ccf3fc3c00cf0333cfcc
noncomputable def c2300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c2300tll c2300tlr
noncomputable def c2300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cf0cf3cf3c0f0f3c03cf30f3fc3c33ce00fc80ff20cff4fff10c3f43cfd0fff43fce
noncomputable def c2300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2300tl c2300tr
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c2300t⟩
theorem c2300tll_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300tll.values = true := by
  decide +kernel
theorem c2300tlr_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300tlr.values = true := by
  decide +kernel
theorem c2300tl_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c2300tll c2300tlr (by decide +kernel) c2300tll_closed c2300tlr_closed
theorem c2300tr_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300tr.values = true := by
  decide +kernel
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2300tl c2300tr (by decide +kernel) c2300tl_closed c2300tr_closed
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 1310839357
noncomputable def c2301tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0f3fc003f0033c3ccf0f0fc3cf30003c3cc30000c3c030f0cc3c0f0
noncomputable def c2301tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc400f13c0c4fc313ccc7ccccf0f33cf0cf3033c30cf0333cfcc
noncomputable def c2301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245772) c2301tll c2301tlr
noncomputable def c2301trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc830ce0cff43ffd00fc8fff10c3f4f3f13f3c403f103fc43cfd
noncomputable def c2301trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3fc3cf0cf3f33c030f3cc3cf00f0cf383fce3f03c0f0f
noncomputable def c2301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c2301trl c2301trr
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2301t⟩
theorem c2301tll_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301tll.values = true := by
  decide +kernel
theorem c2301tlr_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301tlr.values = true := by
  decide +kernel
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245772) c2301tll c2301tlr (by decide +kernel) c2301tll_closed c2301tlr_closed
theorem c2301trl_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301trl.values = true := by
  decide +kernel
theorem c2301trr_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301trr.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c2301trl c2301trr (by decide +kernel) c2301trl_closed c2301trr_closed
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 1310839437
noncomputable def c2302tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xecd43de76e40798003da93cd43de76e66a880036a50000000ca040038003995545a000f6a4f3500038ec9a9c01ef34000b007bcd03cd400006000000000180545200006022d500001809aa20001233b3500038ec
noncomputable def c2302tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9f6601ed59fb350f7474701e601ed59c0000f74b1f545a000143c079800050f3cd43dd1d1e6a8807ba3601e7bcefaaa7d9ef3beaa00000194e080038f799ed3cfa3de67b7b3e8f799ed0001bcece08003807ba4e
noncomputable def c2302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16227801) c2302tl c2302tr
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf63de40018000), (unpackWindows 10 3 5 0x3b3e9e7d9f6603ce6a8aa2decd479a80038000), c2302t⟩
theorem c2302tl_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302tl.values = true := by
  decide +kernel
theorem c2302tr_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302tr.values = true := by
  decide +kernel
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16227801) c2302tl c2302tr (by decide +kernel) c2302tl_closed c2302tr_closed
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 1310839477
noncomputable def c2303tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x371a0079bc88a999be6e8000a0079bc83c6801e6f222a60000ba000000000600f150000180dc5400006022a60079ba0
noncomputable def c2303tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdc557cddf937150f377e43c557cddf9371500037e43c699be6f2371a66f9bc83c54000df90f150f377e4
noncomputable def c2303tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2792332232) c2303tlll c2303tllr
noncomputable def c2303tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37155f37cb13c543cdf2c77150f37cb13c557cdf2c4f150017cb1000e000e2540788003ca98ee2000f2a77150017cb1
noncomputable def c2303tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe3cde394f1d80178e5dc76005e394078df37cd101e23cdf3463b88f37cd100017cdf3463b8df37cd1
noncomputable def c2303tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15957201) c2303tlrl c2303tlrr
noncomputable def c2303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2303tll c2303tlr
noncomputable def c2303trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23b882f9daa00019be4e0a2a7800040e01e20be76ab71ddf378e5dc763cde394003df378e53c777cde3940000065382
noncomputable def c2303trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a9e01e5178f1de6f9946dc779be651b71d80799468ee39be76a800380799463c7601e6518003e6f9946
noncomputable def c2303trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32454450602) c2303trll c2303trlr
noncomputable def c2303trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37155f2863f3c543ca18ff7150f2863f3c557ca18fcf15000863f01e2000143c0000f32a1f00017cca87f715000863f
noncomputable def c2303trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8ee37cca9be3b88f32a6f01e37cca9be3b8e6f955f01e201e557e3b8807955f01e39be557c0788f32a6f
noncomputable def c2303trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2454708028767) c2303trrl c2303trrr
noncomputable def c2303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381533123678) c2303trl c2303trr
noncomputable def c2303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038726953189) c2303tl c2303tr
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19be403cdf371e6e005c0018000), (unpackWindows 8 3 5 0xdc7678ee3b880f1dc5478a80038000), c2303t⟩
theorem c2303tlll_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tlll.values = true := by
  decide +kernel
theorem c2303tllr_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tllr.values = true := by
  decide +kernel
theorem c2303tll_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2792332232) c2303tlll c2303tllr (by decide +kernel) c2303tlll_closed c2303tllr_closed
theorem c2303tlrl_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tlrl.values = true := by
  decide +kernel
theorem c2303tlrr_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tlrr.values = true := by
  decide +kernel
theorem c2303tlr_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15957201) c2303tlrl c2303tlrr (by decide +kernel) c2303tlrl_closed c2303tlrr_closed
theorem c2303tl_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2303tll c2303tlr (by decide +kernel) c2303tll_closed c2303tlr_closed
theorem c2303trll_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303trll.values = true := by
  decide +kernel
theorem c2303trlr_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303trlr.values = true := by
  decide +kernel
theorem c2303trl_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32454450602) c2303trll c2303trlr (by decide +kernel) c2303trll_closed c2303trlr_closed
theorem c2303trrl_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303trrl.values = true := by
  decide +kernel
theorem c2303trrr_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303trrr.values = true := by
  decide +kernel
theorem c2303trr_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2454708028767) c2303trrl c2303trrr (by decide +kernel) c2303trrl_closed c2303trrr_closed
theorem c2303tr_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381533123678) c2303trl c2303trr (by decide +kernel) c2303trl_closed c2303trr_closed
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038726953189) c2303tl c2303tr (by decide +kernel) c2303tl_closed c2303tr_closed
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 1310839537
noncomputable def c2304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3ff000f1f00f3c0fcf0ff0f3f003fc0f0f0000c3c03000fc0fff0
noncomputable def c2304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3c03c0f0f3c33c03f203fc833fd03fc430fd0fff433ce
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2304t⟩
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tl.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tr.values = true := by
  decide +kernel
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 1310839557
noncomputable def c2305tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc40ff1f3ff000f13c3c7c03cf03f003f0000c3c03003fc3c3fc
noncomputable def c2305tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3c03c0f0f3c33c0ff20cf383ffd0c3f433fd00fc83fce
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2305t⟩
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tl.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tr.values = true := by
  decide +kernel
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 1310839577
noncomputable def c2306tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xca072b456f56dc3bd15bd5b732b40ef56dccad0000db70ef400036dc3bd03bd5b732b95eb7ac03be401deb000095eb7ac0002401deb000000000180cad00000600ef40000180cae401deb00ef95eb7ac0
noncomputable def c2306tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7e575bd6f2400056f5bc95e575bd6f25f958ef5bc900003bd6f257958ef5bc901de3bd6f272bcd6f55b5caf23bd56d4efc8ef55b5caf2000d6d57958003ba17e56000ee840778003ba13bf2000d6d4efcd6f55b5
noncomputable def c2306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538325) c2306tll c2306tlr
noncomputable def c2306trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf7ade0f8efcdeb782e000e01de0f8efc807782e01df7ab728b2bc807782ecaf37ade0b9795deadca27e5601b7288077806dca200017adce080038ef57dd000f5bd5f7400000653825e5601b7289f95deadca2
noncomputable def c2306trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1df5bc259d795d6f09677e575bc259df958ef096701df7add15d7958ef096701de3bc259d795deb74577e5601dd15c077807745700015bc247df95800040f01de000103c0000ef091f5e5601dd15df95deb7457
noncomputable def c2306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620679066639) c2306trl c2306trr
noncomputable def c2306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32169221065) c2306tl c2306tr
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f5b8077adea3bd40018000), (unpackWindows 7 3 5 0x77e72bc80ef7e56bcac0038000), c2306t⟩
theorem c2306tll_closed : every (GhostNGram.checkLocal c2306M c2306S 2) c2306tll.values = true := by
  decide +kernel
theorem c2306tlr_closed : every (GhostNGram.checkLocal c2306M c2306S 2) c2306tlr.values = true := by
  decide +kernel
theorem c2306tl_closed : every (GhostNGram.checkLocal c2306M c2306S 2) c2306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538325) c2306tll c2306tlr (by decide +kernel) c2306tll_closed c2306tlr_closed
theorem c2306trl_closed : every (GhostNGram.checkLocal c2306M c2306S 2) c2306trl.values = true := by
  decide +kernel
theorem c2306trr_closed : every (GhostNGram.checkLocal c2306M c2306S 2) c2306trr.values = true := by
  decide +kernel
theorem c2306tr_closed : every (GhostNGram.checkLocal c2306M c2306S 2) c2306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620679066639) c2306trl c2306trr (by decide +kernel) c2306trl_closed c2306trr_closed
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 2) c2306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32169221065) c2306tl c2306tr (by decide +kernel) c2306tl_closed c2306tr_closed
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 1317239237
noncomputable def c2307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f133c7cf13333ccc00c3030c0300f1
noncomputable def c2307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fcff8ffefffbff20fcb3f23fc83fe
noncomputable def c2307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2307tl c2307tr
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2307t⟩
theorem c2307tl_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tl.values = true := by
  decide +kernel
theorem c2307tr_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tr.values = true := by
  decide +kernel
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2307tl c2307tr (by decide +kernel) c2307tl_closed c2307tr_closed
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 1317239277
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd33c7cf103f7ccc03c4c3000c303033330f1
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03f3fe3ffbffeffcb03e0fcb3f23fc83fe
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 1317239297
noncomputable def c2309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4cf1f3c4cfdf3300f100c303033330f1
noncomputable def c2309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3ffbffec03c3fecfc8ff2ffcb3fe
noncomputable def c2309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2309tl c2309tr
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2309t⟩
theorem c2309tl_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tl.values = true := by
  decide +kernel
theorem c2309tr_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tr.values = true := by
  decide +kernel
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2309tl c2309tr (by decide +kernel) c2309tl_closed c2309tr_closed
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 1317239337
noncomputable def c2310tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f30c3c33f0f0c333000c303030c0f30
noncomputable def c2310tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf330cc3333ccccc30f0c3033c0c0c33f0c
noncomputable def c2310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c2310tll c2310tlr
noncomputable def c2310trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fd33f7cfdf3c4ff1ff300f133c7ff1
noncomputable def c2310trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f0ff8ffefffbc0f
noncomputable def c2310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2310trl c2310trr
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2310t⟩
theorem c2310tll_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tll.values = true := by
  decide +kernel
theorem c2310tlr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tlr.values = true := by
  decide +kernel
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c2310tll c2310tlr (by decide +kernel) c2310tll_closed c2310tlr_closed
theorem c2310trl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310trl.values = true := by
  decide +kernel
theorem c2310trr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310trr.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2310trl c2310trr (by decide +kernel) c2310trl_closed c2310trr_closed
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 1317239377
noncomputable def c2311tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333300cf030cf000c3030f0c3cf0
noncomputable def c2311tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff7cf1f0c40f133c4cfd
noncomputable def c2311tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2311tll c2311tlr
noncomputable def c2311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333cffef3f83fefffbf3e0cf8f3e30f8c32f0c83f2f0f8cfe
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2311t⟩
theorem c2311tll_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tll.values = true := by
  decide +kernel
theorem c2311tlr_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tlr.values = true := by
  decide +kernel
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2311tll c2311tlr (by decide +kernel) c2311tll_closed c2311tlr_closed
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tr.values = true := by
  decide +kernel
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 1317239437
noncomputable def c2312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cffefff83f233f7cfd0ff8cf1f3f00f1f0f0030c0c3c3033f3cf1
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2312t⟩
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  decide +kernel
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 1317239477
noncomputable def c2313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cffefffbc3ef3f43f20ffbcf103c4cf133f0030c0c3c30f3f0cfd
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2313t⟩
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  decide +kernel
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 1317239497
noncomputable def c2314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef03c3fe33f43f23ff80f133c4cfc00c3030f3f3cf1
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2314t⟩
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  decide +kernel
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 1317239537
noncomputable def c2315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4ffcfff03fc33f3cfccff303c3fc3ff0f3c0030c0c0cf00fc30fc
noncomputable def c2315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cffefff8ccf0fc8ffdfff4cfdf3c43f10ff43fe
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2315t⟩
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tl.values = true := by
  decide +kernel
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tr.values = true := by
  decide +kernel
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 1317239557
noncomputable def c2316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c4cf1f3c4cfc00c3030c0f3cfc
noncomputable def c2316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffffbc0f333c3fe3ff7ffd0fc8ffe
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2316t⟩
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tl.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tr.values = true := by
  decide +kernel
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 1317239577
noncomputable def c2317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef03c3fe33f43f23ff80f133c4cfc00c3030f3f3cf1
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2317t⟩
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  decide +kernel
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 1320439217
noncomputable def c2318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc0f0fc83fe3ffbcf133f40f100c303033c7cfd
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2318t⟩
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  decide +kernel
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 1323639217
noncomputable def c2319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cffefffbcfef0f8cfe0ffbc32f3c4cfd03c4030c0c3c3133c43f2
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2319t⟩
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319t.values = true := by
  decide +kernel
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 1326839237
noncomputable def c2320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbcf133f7cfd03c70f100c3030c030cf1
noncomputable def c2320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffffbc0f333f3fe3fcbff20ff8ffe
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2320t⟩
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320tl.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320tr.values = true := by
  decide +kernel
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 1326839277
noncomputable def c2321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc83f2f3c4cfdf3f40f1c3c700c00c303030c4cf1
noncomputable def c2321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffff8c0ff03c3fecff80fe3fcbff2c3f8ffe
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2321t⟩
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tl.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tr.values = true := by
  decide +kernel
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 1326839337
noncomputable def c2322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c4cf1f3c7c3000c303030c300c
noncomputable def c2322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333cffef3f43f20ffbffe
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2322t⟩
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tl.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tr.values = true := by
  decide +kernel
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 1326839357
noncomputable def c2323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cf1f3c4cfd30c7c3100c3030c0300f1
noncomputable def c2323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333cffe33fbcfe0ffbffe
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2323t⟩
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tl.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tr.values = true := by
  decide +kernel
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 1326839377
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233c7cf133f7c3100c3030c0300f1
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffffbc0f333c3fe0fc8cfef3f8ffe
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 1326839437
noncomputable def c2325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf3c40fdc3f40f1c3c4c3000c3030c0f0cf1
noncomputable def c2325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe303fc0f0ffb3fecfc8ff2ffc8ffe
noncomputable def c2325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2325tl c2325tr
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2325t⟩
theorem c2325tl_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tl.values = true := by
  decide +kernel
theorem c2325tr_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tr.values = true := by
  decide +kernel
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2325tl c2325tr (by decide +kernel) c2325tl_closed c2325tr_closed
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 1326839457
noncomputable def c2326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2f3c4cfdf3f40f1c3c703c00c303030c4cf1
noncomputable def c2326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe303fc0f0ffb3feffc80fec3f8ffe
noncomputable def c2326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2326tl c2326tr
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2326t⟩
theorem c2326tl_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tl.values = true := by
  decide +kernel
theorem c2326tr_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tr.values = true := by
  decide +kernel
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2326tl c2326tr (by decide +kernel) c2326tl_closed c2326tr_closed
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 1326839477
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83f2f3c4cfdf3f40f1c3c703c00c3030f0c4cf1
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cffefffbc0ff3f83fe3fcbff233fb3fe
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 1326839537
noncomputable def c2328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c4cf1f3c7cf000c303033c303c
noncomputable def c2328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffffbc0f333c3fe3ff7ffd0fc8ffe
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2328t⟩
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tl.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tr.values = true := by
  decide +kernel
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 1326839557
noncomputable def c2329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffff83fe3ffbc0f33f4cf1f3c703c00c303003c43f2
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2329t⟩
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  decide +kernel
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 1333239237
noncomputable def c2330tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33000cc0300cccfc0ff000c30300fc3ff0
noncomputable def c2330tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f1cf30fccff330f1
noncomputable def c2330tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2330tll c2330tlr
noncomputable def c2330trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbffd0fcb3f20ff73fdffc4cfdf3f4ffd
noncomputable def c2330trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fffe0ffb3fe3ffbc0f
noncomputable def c2330tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2330trl c2330trr
noncomputable def c2330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2330tl c2330tr
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2330t⟩
theorem c2330tll_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tll.values = true := by
  decide +kernel
theorem c2330tlr_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tlr.values = true := by
  decide +kernel
theorem c2330tl_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2330tll c2330tlr (by decide +kernel) c2330tll_closed c2330tlr_closed
theorem c2330trl_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330trl.values = true := by
  decide +kernel
theorem c2330trr_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330trr.values = true := by
  decide +kernel
theorem c2330tr_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2330trl c2330trr (by decide +kernel) c2330trl_closed c2330trr_closed
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2330tl c2330tr (by decide +kernel) c2330tl_closed c2330tr_closed
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 1333239277
noncomputable def c2331tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc0f30ff0ffc300cc3c03f000c303003c33f0
noncomputable def c2331tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7cf10fc73f103c70f13f33fcc30c4cf1
noncomputable def c2331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2331tll c2331tlr
noncomputable def c2331trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff200f83f2cfc8ff23ff7ffdf3f43fdcff4032
noncomputable def c2331trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf3ffbffec3f83fecffbc0f
noncomputable def c2331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2331trl c2331trr
noncomputable def c2331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2331tl c2331tr
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2331t⟩
theorem c2331tll_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tll.values = true := by
  decide +kernel
theorem c2331tlr_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tlr.values = true := by
  decide +kernel
theorem c2331tl_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2331tll c2331tlr (by decide +kernel) c2331tll_closed c2331tlr_closed
theorem c2331trl_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331trl.values = true := by
  decide +kernel
theorem c2331trr_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331trr.values = true := by
  decide +kernel
theorem c2331tr_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2331trl c2331trr (by decide +kernel) c2331trl_closed c2331trr_closed
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2331tl c2331tr (by decide +kernel) c2331tl_closed c2331tr_closed
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 1333239297
noncomputable def c2332t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03c03cf00fc833fe0003c00f13c3c400cc000c3c03003f3030fd
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2332t⟩
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332t.values = true := by
  decide +kernel
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 1333239337
noncomputable def c2333tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc0f30fcc30f0f0c033000c303030c3330
noncomputable def c2333tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf33f0cc3303cc0c3330cc030c0cf030f0c
noncomputable def c2333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c2333tll c2333tlr
noncomputable def c2333trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7ff103f4cfdf3c43f1ff300f133c4ff1
noncomputable def c2333trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccffff8c0f0fc83fe3ffbc0f
noncomputable def c2333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2333trl c2333trr
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2333t⟩
theorem c2333tll_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tll.values = true := by
  decide +kernel
theorem c2333tlr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tlr.values = true := by
  decide +kernel
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c2333tll c2333tlr (by decide +kernel) c2333tll_closed c2333tlr_closed
theorem c2333trl_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333trl.values = true := by
  decide +kernel
theorem c2333trr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333trr.values = true := by
  decide +kernel
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2333trl c2333trr (by decide +kernel) c2333trl_closed c2333trr_closed
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 1333239377
noncomputable def c2334tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c2334tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7f3103c4cf13f33fccf3303cccf33c31
noncomputable def c2334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2334tll c2334tlr
noncomputable def c2334trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f20cf83323ccbf323ff4c323fc7ff133f7c32
noncomputable def c2334trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf0ff8ffefcf8cfef3fbffe
noncomputable def c2334tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2334trl c2334trr
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2334t⟩
theorem c2334tll_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tll.values = true := by
  decide +kernel
theorem c2334tlr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tlr.values = true := by
  decide +kernel
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2334tll c2334tlr (by decide +kernel) c2334tll_closed c2334tlr_closed
theorem c2334trl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334trl.values = true := by
  decide +kernel
theorem c2334trr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334trr.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2334trl c2334trr (by decide +kernel) c2334trl_closed c2334trr_closed
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 1333239437
noncomputable def c2335tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f30fcffc303c30f03f0cfc0c3000c3030f0c0ff0
noncomputable def c2335tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf13ff3ffcf3f03fccff00f1
noncomputable def c2335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2335tll c2335tlr
noncomputable def c2335trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb3fd3ff7ffd33f7cfdffc40fdc3f43fd
noncomputable def c2335trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf3ffbffeffc83fecff8c0f
noncomputable def c2335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2335trl c2335trr
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2335t⟩
theorem c2335tll_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tll.values = true := by
  decide +kernel
theorem c2335tlr_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tlr.values = true := by
  decide +kernel
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2335tll c2335tlr (by decide +kernel) c2335tll_closed c2335tlr_closed
theorem c2335trl_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335trl.values = true := by
  decide +kernel
theorem c2335trr_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335trr.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2335trl c2335trr (by decide +kernel) c2335trl_closed c2335trr_closed
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 1333239477
noncomputable def c2336tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccff303c03f30fccfc0ff000c30300fc3ff0
noncomputable def c2336tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c3c4cf1fff3c3103c7cf1
noncomputable def c2336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2336tll c2336tlr
noncomputable def c2336trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff230f83f2cfc8ff23ff7ffdf3f43fdcff4c32
noncomputable def c2336trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf3ffbffef3f83fecffbc0f
noncomputable def c2336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2336trl c2336trr
noncomputable def c2336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2336tl c2336tr
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2336t⟩
theorem c2336tll_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tll.values = true := by
  decide +kernel
theorem c2336tlr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tlr.values = true := by
  decide +kernel
theorem c2336tl_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2336tll c2336tlr (by decide +kernel) c2336tll_closed c2336tlr_closed
theorem c2336trl_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336trl.values = true := by
  decide +kernel
theorem c2336trr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336trr.values = true := by
  decide +kernel
theorem c2336tr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2336trl c2336trr (by decide +kernel) c2336trl_closed c2336trr_closed
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2336tl c2336tr (by decide +kernel) c2336tl_closed c2336tr_closed
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 1333239537
noncomputable def c2337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf1fff00f1cff30fc0ff0ffcffc03f03fc0cf000c3030f3c303c
noncomputable def c2337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fffef03fccf0ffbffd0fc83fd0fc4cfd3ff4ffe
noncomputable def c2337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2337tl c2337tr
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2337t⟩
theorem c2337tl_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tl.values = true := by
  decide +kernel
theorem c2337tr_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tr.values = true := by
  decide +kernel
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2337tl c2337tr (by decide +kernel) c2337tl_closed c2337tr_closed
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 1333239557
noncomputable def c2338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c7ffc03c7cf1cff30fc0ff03f000c3030c0f0ffc
noncomputable def c2338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccffffbc0ff33c3f20ff8ffd33f43fdfff4ffe
noncomputable def c2338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2338tl c2338tr
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2338t⟩
theorem c2338tl_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tl.values = true := by
  decide +kernel
theorem c2338tr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tr.values = true := by
  decide +kernel
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2338tl c2338tr (by decide +kernel) c2338tl_closed c2338tr_closed
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 1333239577
noncomputable def c2339tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x76ceb3aec6edb3acebb0edb00037e43b6c3ccd7536db0f335d4db6c000df900000f33a9c3b6d3acd750f140000180000000006036d4000018000013acea736db4eb35d4
noncomputable def c2339tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdb76000daf4003ceb36d53b763ccdab76dd8f336ad3b76000daf40788003ca13b773acdab400380038956eda3ccebb000000032816eda000f2876ddceb36ad
noncomputable def c2339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31825541868) c2339tll c2339tlr
noncomputable def c2339trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x380799c601db59af768edd80799b63b7799d66db6dde6759b6db7601e66d8eddd6759b6db7759d66d8000667538200000194e080005675382000f59d66d8003e6759b6
noncomputable def c2339trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1da01e6d3dbb68079b4f6edb59d6d3c076e675b4f6edb99d6d3dbb6800040f01e2000103c076806fdda01db99af769bb6e66bdda6eda01bf768076d675b4f
noncomputable def c2339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1904505961946) c2339trl c2339trr
noncomputable def c2339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955463381) c2339tl c2339tr
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1e733ad6751e673acc0018000), (unpackWindows 7 3 5 0x1b6ecedd80f16eda03b40038000), c2339t⟩
theorem c2339tll_closed : every (GhostNGram.checkLocal c2339M c2339S 2) c2339tll.values = true := by
  decide +kernel
theorem c2339tlr_closed : every (GhostNGram.checkLocal c2339M c2339S 2) c2339tlr.values = true := by
  decide +kernel
theorem c2339tl_closed : every (GhostNGram.checkLocal c2339M c2339S 2) c2339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31825541868) c2339tll c2339tlr (by decide +kernel) c2339tll_closed c2339tlr_closed
theorem c2339trl_closed : every (GhostNGram.checkLocal c2339M c2339S 2) c2339trl.values = true := by
  decide +kernel
theorem c2339trr_closed : every (GhostNGram.checkLocal c2339M c2339S 2) c2339trr.values = true := by
  decide +kernel
theorem c2339tr_closed : every (GhostNGram.checkLocal c2339M c2339S 2) c2339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1904505961946) c2339trl c2339trr (by decide +kernel) c2339trl_closed c2339trr_closed
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 2) c2339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955463381) c2339tl c2339tr (by decide +kernel) c2339tl_closed c2339tr_closed
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 1336439237
noncomputable def c2340tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf330cc0f3300c00c303000300cc
noncomputable def c2340tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4ff1ffc43f1c3c4cf1f3c73f1
noncomputable def c2340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2340tll c2340tlr
noncomputable def c2340trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbffd0ff73fd3ff43f2
noncomputable def c2340trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0fcff8ffefff8ccf
noncomputable def c2340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2340trl c2340trr
noncomputable def c2340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2340tl c2340tr
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2340t⟩
theorem c2340tll_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tll.values = true := by
  decide +kernel
theorem c2340tlr_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tlr.values = true := by
  decide +kernel
theorem c2340tl_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2340tll c2340tlr (by decide +kernel) c2340tll_closed c2340tlr_closed
theorem c2340trl_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340trl.values = true := by
  decide +kernel
theorem c2340trr_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340trr.values = true := by
  decide +kernel
theorem c2340tr_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2340trl c2340trr (by decide +kernel) c2340trl_closed c2340trr_closed
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2340tl c2340tr (by decide +kernel) c2340tl_closed c2340tr_closed
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 1336439277
noncomputable def c2341tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c40f1c3c70cc00c3030c0333cc
noncomputable def c2341tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff7ff10fc73f13fc4cfd
noncomputable def c2341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2341tll c2341tlr
noncomputable def c2341trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30feffc803e03fb3f2fff40320fc8ff2
noncomputable def c2341trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0fcff8ffefff8ccf
noncomputable def c2341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2341trl c2341trr
noncomputable def c2341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2341tl c2341tr
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2341t⟩
theorem c2341tll_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341tll.values = true := by
  decide +kernel
theorem c2341tlr_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341tlr.values = true := by
  decide +kernel
theorem c2341tl_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2341tll c2341tlr (by decide +kernel) c2341tll_closed c2341tlr_closed
theorem c2341trl_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341trl.values = true := by
  decide +kernel
theorem c2341trr_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341trr.values = true := by
  decide +kernel
theorem c2341tr_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2341trl c2341trr (by decide +kernel) c2341trl_closed c2341trr_closed
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2341tl c2341tr (by decide +kernel) c2341tl_closed c2341tr_closed
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 1336439297
noncomputable def c2342tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ff430fdcc3f40ffd003c700f1000c3c03030330f0f1
noncomputable def c2342tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cfc003cf00f0cf3c33fe00fcb03f230fcb33fe
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2342t⟩
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tl.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tr.values = true := by
  decide +kernel
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 1336439337
noncomputable def c2343tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03cc3f30c3c3c3000c303030c3330
noncomputable def c2343tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc7cf10fc40f1cc330cccf30cf1
noncomputable def c2343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c2343tll c2343tlr
noncomputable def c2343trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffefff43f20ff83fd03f4cfdf3f4ffd
noncomputable def c2343trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f303fc0f3c3cccf
noncomputable def c2343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2343trl c2343trr
noncomputable def c2343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2343tl c2343tr
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2343t⟩
theorem c2343tll_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tll.values = true := by
  decide +kernel
theorem c2343tlr_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tlr.values = true := by
  decide +kernel
theorem c2343tl_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c2343tll c2343tlr (by decide +kernel) c2343tll_closed c2343tlr_closed
theorem c2343trl_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343trl.values = true := by
  decide +kernel
theorem c2343trr_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343trr.values = true := by
  decide +kernel
theorem c2343tr_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2343trl c2343trr (by decide +kernel) c2343trl_closed c2343trr_closed
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2343tl c2343tr (by decide +kernel) c2343tl_closed c2343tr_closed
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
