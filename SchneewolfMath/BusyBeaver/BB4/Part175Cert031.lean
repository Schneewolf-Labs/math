import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c2255M : Machine 4 := unpackMachine4 20517997457
noncomputable def c2255tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c2255tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0df3c43f1f0c7f3103c7ff1
noncomputable def c2255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2255tll c2255tlr
noncomputable def c2255trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3ef0cbf32f334fcdff37cf2
noncomputable def c2255trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f33fbcfe3ff8c3f
noncomputable def c2255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2255trl c2255trr
noncomputable def c2255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2255tl c2255tr
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2255t⟩
theorem c2255tll_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tll.values = true := by
  decide +kernel
theorem c2255tlr_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tlr.values = true := by
  decide +kernel
theorem c2255tl_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2255tll c2255tlr (by decide +kernel) c2255tll_closed c2255tlr_closed
theorem c2255trl_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255trl.values = true := by
  decide +kernel
theorem c2255trr_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255trr.values = true := by
  decide +kernel
theorem c2255tr_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2255trl c2255trr (by decide +kernel) c2255trl_closed c2255trr_closed
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2255tl c2255tr (by decide +kernel) c2255tl_closed c2255tr_closed
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 20518157457
noncomputable def c2256tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c2256tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0df3c43f1f0c7f3103c7ff1
noncomputable def c2256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2256tll c2256tlr
noncomputable def c2256trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3ef0cbf32f334fcdff37cf2
noncomputable def c2256trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f33fbcfe3ff8c3f
noncomputable def c2256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2256trl c2256trr
noncomputable def c2256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2256tl c2256tr
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2256t⟩
theorem c2256tll_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tll.values = true := by
  decide +kernel
theorem c2256tlr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tlr.values = true := by
  decide +kernel
theorem c2256tl_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2256tll c2256tlr (by decide +kernel) c2256tll_closed c2256tlr_closed
theorem c2256trl_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256trl.values = true := by
  decide +kernel
theorem c2256trr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256trr.values = true := by
  decide +kernel
theorem c2256tr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2256trl c2256trr (by decide +kernel) c2256trl_closed c2256trr_closed
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2256tl c2256tr (by decide +kernel) c2256tl_closed c2256tr_closed
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 20518317457
noncomputable def c2257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcfcf00fc33f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c2257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc34ccd3037c0d3c37cf10fc7f31fff3c3103c7ff1
noncomputable def c2257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2257tll c2257tlr
noncomputable def c2257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbcfef0f8f3efcfbcf2ffcbc323f37fcdfcc8c3e
noncomputable def c2257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff0fc33ffff803f30fcf3f
noncomputable def c2257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2257trl c2257trr
noncomputable def c2257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2257tl c2257tr
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2257t⟩
theorem c2257tll_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tll.values = true := by
  decide +kernel
theorem c2257tlr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tlr.values = true := by
  decide +kernel
theorem c2257tl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2257tll c2257tlr (by decide +kernel) c2257tll_closed c2257tlr_closed
theorem c2257trl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257trl.values = true := by
  decide +kernel
theorem c2257trr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257trr.values = true := by
  decide +kernel
theorem c2257tr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2257trl c2257trr (by decide +kernel) c2257trl_closed c2257trr_closed
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2257tl c2257tr (by decide +kernel) c2257tl_closed c2257tr_closed
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 20515437477
noncomputable def c2258tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x52c35de8d10014b0037a3446092c00de8d1183657916d7382e36037953490b8d86ce84d2401395e45b5ce0b8d80000090c0000177910c0000000de543006092c00000c000000000003006091800000c00014b0000030025d2c00000c0000006ce85314
noncomputable def c2258tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x50000de2d00001e543140636090000dd19000000003140492e35de45b6060d9400035de000007910c50124b8c37916d80b8d87916c95c14b8c37916d80014b0037a3540052db5de8d11824b6d77a3442e3600003257052e35de45b60
noncomputable def c2258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 424733836813124) c2258tll c2258tlr
noncomputable def c2258trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x8d82577912dba360d0037a5568d82437912db800055de44b0e6097400002c3800050de44b0e0001437952c38000500000b0e0004d16d77a563609000006028d83400d77a55825d0000de2d0052de45b3a35824b7916ce8d8d83516d77a56360900000b0e
noncomputable def c2258trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x23609003795772e361b5de44dc00006d77914f8d82516ce84bcb8d8003791270001516ce84bcb8d80d7791370004d16ce961892e345b5d87a8d83516ce961892e30035d87a24b8c000361e852e30035d87a14b8d16d761e8000000379517
noncomputable def c2258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91134911109242) c2258trl c2258trr
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 622362236083757) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x6d77835de00379e45b45b5c00d70de5577910de4516ce0000c0000), (unpackWindows 11 3 6 0x92e314b8d825d2e36000138d835824b0052e3609000140000), c2258t⟩
theorem c2258tll_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258tll.values = true := by
  decide +kernel
theorem c2258tlr_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258tlr.values = true := by
  decide +kernel
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 424733836813124) c2258tll c2258tlr (by decide +kernel) c2258tll_closed c2258tlr_closed
theorem c2258trl_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258trl.values = true := by
  decide +kernel
theorem c2258trr_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258trr.values = true := by
  decide +kernel
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91134911109242) c2258trl c2258trr (by decide +kernel) c2258trl_closed c2258trr_closed
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 622362236083757) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 20515917477
noncomputable def c2259tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28003c1d0001868ca04000622328129fa9ba6f400538078ec429fa0026f40000000328103ff74de6a00005d5b79403fe04de6a00004f0d18000000000600053800018000003c44600053de78eb4
noncomputable def c2259tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3f6804dd33cfda5d374cf000a9bab67cfda000048f000001e225c0005e786bf29fa9bce9880028f1138e29fa000e988002800038e014f74dd5d4007a6f3c7d000b3c34e38007a6eafee
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22415635829) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbcf001e2e9b81374de63c46786a6ea4dd200240018000), (unpackWindows 5 3 5 0x14fd001e029c0028000), c2259t⟩
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259tl.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259tr.values = true := by
  decide +kernel
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22415635829) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 20516237477
noncomputable def c2260tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c2260tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10fc7cfcfcf00fc33f3ffc
noncomputable def c2260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2260tll c2260tlr
noncomputable def c2260trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbfc230fbf023f37fcdf00bcc2
noncomputable def c2260trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffefcf8cfef3fbffe
noncomputable def c2260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2260trl c2260trr
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2260tl c2260tr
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
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2260trl c2260trr (by decide +kernel) c2260trl_closed c2260trr_closed
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 20516397477
noncomputable def c2261tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c2261tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3c37f0d3334c0dfff00f10fc7c0d
noncomputable def c2261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2261tll c2261tlr
noncomputable def c2261trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cfbcc2ff37c02fc0bfc2
noncomputable def c2261trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ff3f8ffefff8c3f
noncomputable def c2261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2261trl c2261trr
noncomputable def c2261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2261tl c2261tr
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2261t⟩
theorem c2261tll_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tll.values = true := by
  decide +kernel
theorem c2261tlr_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tlr.values = true := by
  decide +kernel
theorem c2261tl_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2261tll c2261tlr (by decide +kernel) c2261tll_closed c2261tlr_closed
theorem c2261trl_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261trl.values = true := by
  decide +kernel
theorem c2261trr_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261trr.values = true := by
  decide +kernel
theorem c2261tr_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2261trl c2261trr (by decide +kernel) c2261trl_closed c2261trr_closed
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2261tl c2261tr (by decide +kernel) c2261tl_closed c2261tr_closed
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 20516557477
noncomputable def c2262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3343f13337ffc33f3cfc03c7f3cffc3c3c03c0030f0c3f30f3c00fc
noncomputable def c2262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffe33fbcfefff8f3e30fbc3ef30bfcdf00bf02ff0bf3e
noncomputable def c2262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2262tl c2262tr
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2262t⟩
theorem c2262tl_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tl.values = true := by
  decide +kernel
theorem c2262tr_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tr.values = true := by
  decide +kernel
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2262tl c2262tr (by decide +kernel) c2262tl_closed c2262tr_closed
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 20516717477
noncomputable def c2263tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3ff0f0f00f000c3c30fcc3cf0
noncomputable def c2263tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf3340f133f3cfcfff03f1
noncomputable def c2263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2263tll c2263tlr
noncomputable def c2263trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbc3e3cfbfc2f00bf02f308c3e
noncomputable def c2263trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff3f8ffefffbc3f
noncomputable def c2263tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2263trl c2263trr
noncomputable def c2263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2263tl c2263tr
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2263t⟩
theorem c2263tll_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tll.values = true := by
  decide +kernel
theorem c2263tlr_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tlr.values = true := by
  decide +kernel
theorem c2263tl_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2263tll c2263tlr (by decide +kernel) c2263tll_closed c2263tlr_closed
theorem c2263trl_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263trl.values = true := by
  decide +kernel
theorem c2263trr_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263trr.values = true := by
  decide +kernel
theorem c2263tr_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2263trl c2263trr (by decide +kernel) c2263trl_closed c2263trr_closed
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2263tl c2263tr (by decide +kernel) c2263tl_closed c2263tr_closed
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 20517037477
noncomputable def c2264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3343f13337ffc33f3cfc03c7f3cffc3c3c03c0030f0c3f30f3c00fc
noncomputable def c2264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffe33fbcfefff8f3e30fbc3ef3cbfcdf0cbf32ffcbf3e
noncomputable def c2264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2264tl c2264tr
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2264t⟩
theorem c2264tl_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tl.values = true := by
  decide +kernel
theorem c2264tr_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tr.values = true := by
  decide +kernel
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2264tl c2264tr (by decide +kernel) c2264tl_closed c2264tr_closed
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 20517197477
noncomputable def c2265tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c2265tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d0fc7ff1f0340f1fff3c31fcc7cf1
noncomputable def c2265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2265tll c2265tlr
noncomputable def c2265trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3ef0cbf32f334fcdff37cf2
noncomputable def c2265trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe33fbcfe3ff8c3f
noncomputable def c2265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2265trl c2265trr
noncomputable def c2265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2265tl c2265tr
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2265t⟩
theorem c2265tll_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tll.values = true := by
  decide +kernel
theorem c2265tlr_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tlr.values = true := by
  decide +kernel
theorem c2265tl_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2265tll c2265tlr (by decide +kernel) c2265tll_closed c2265tlr_closed
theorem c2265trl_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265trl.values = true := by
  decide +kernel
theorem c2265trr_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265trr.values = true := by
  decide +kernel
theorem c2265tr_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2265trl c2265trr (by decide +kernel) c2265trl_closed c2265trr_closed
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2265tl c2265tr (by decide +kernel) c2265tl_closed c2265tr_closed
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 20517357477
noncomputable def c2266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3343f13337ffc33f3cfc03c7f3cffc3c3c03c0030f0c3f30f3c00fc
noncomputable def c2266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffe33fbcfefff8f3e30fbc3ef3cbfcdf0cbf32ffcbf3e
noncomputable def c2266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2266tl c2266tr
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2266t⟩
theorem c2266tl_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tl.values = true := by
  decide +kernel
theorem c2266tr_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tr.values = true := by
  decide +kernel
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2266tl c2266tr (by decide +kernel) c2266tl_closed c2266tr_closed
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 20517837477
noncomputable def c2267tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3ff0f0f00f000c3c30fcc3cf0
noncomputable def c2267tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3343f13337ffc33f3cfc3ff00f1
noncomputable def c2267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2267tll c2267tlr
noncomputable def c2267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffe33fbcfefff8f3e30fbc3ef3cbfcdf0cbf32ffcbf3e
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2267t⟩
theorem c2267tll_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tll.values = true := by
  decide +kernel
theorem c2267tlr_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tlr.values = true := by
  decide +kernel
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2267tll c2267tlr (by decide +kernel) c2267tll_closed c2267tlr_closed
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tr.values = true := by
  decide +kernel
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 20517997477
noncomputable def c2268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3343f13337ffc33f3cfc03c7f3cffc3c3c03c0030f0c3f30f3c00fc
noncomputable def c2268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffe33fbcfefff8f3e30fbc3ef3cbfcdf0cbf32ffcbf3e
noncomputable def c2268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2268tl c2268tr
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2268t⟩
theorem c2268tl_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tl.values = true := by
  decide +kernel
theorem c2268tr_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tr.values = true := by
  decide +kernel
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2268tl c2268tr (by decide +kernel) c2268tl_closed c2268tr_closed
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 20518157477
noncomputable def c2269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3343f13337ffc33f3cfc03c7f3cffc3c3c03c0030f0c3f30f3c00fc
noncomputable def c2269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffe33fbcfefff8f3e30fbc3ef3cbfcdf0cbf32ffcbf3e
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2269t⟩
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tl.values = true := by
  decide +kernel
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tr.values = true := by
  decide +kernel
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 20518317477
noncomputable def c2270tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c2270tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0fc4ccdf337ffcf3f03fc3ff00f1
noncomputable def c2270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2270tll c2270tlr
noncomputable def c2270trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0f8f3efcfbff2f0cbf32f3c8c3e
noncomputable def c2270trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f3ffbffe0cfff3f
noncomputable def c2270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2270trl c2270trr
noncomputable def c2270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2270tl c2270tr
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2270t⟩
theorem c2270tll_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tll.values = true := by
  decide +kernel
theorem c2270tlr_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tlr.values = true := by
  decide +kernel
theorem c2270tl_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2270tll c2270tlr (by decide +kernel) c2270tll_closed c2270tlr_closed
theorem c2270trl_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270trl.values = true := by
  decide +kernel
theorem c2270trr_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270trr.values = true := by
  decide +kernel
theorem c2270tr_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2270trl c2270trr (by decide +kernel) c2270trl_closed c2270trr_closed
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2270tl c2270tr (by decide +kernel) c2270tl_closed c2270tr_closed
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 20963277497
noncomputable def c2271tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c2271tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d3037c0d3c340f1f3f0ffcfff03f1
noncomputable def c2271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2271tll c2271tlr
noncomputable def c2271trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0333f8ffef00cc3ef334fcdff34f3e
noncomputable def c2271trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3ffc3fff0c03f30fc33f
noncomputable def c2271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2271trl c2271trr
noncomputable def c2271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2271tl c2271tr
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2271t⟩
theorem c2271tll_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tll.values = true := by
  decide +kernel
theorem c2271tlr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tlr.values = true := by
  decide +kernel
theorem c2271tl_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2271tll c2271tlr (by decide +kernel) c2271tll_closed c2271tlr_closed
theorem c2271trl_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271trl.values = true := by
  decide +kernel
theorem c2271trr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271trr.values = true := by
  decide +kernel
theorem c2271tr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2271trl c2271trr (by decide +kernel) c2271trl_closed c2271trr_closed
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2271tl c2271tr (by decide +kernel) c2271tl_closed c2271tr_closed
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 21027277497
noncomputable def c2272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c2272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf3340f1f3f0ffcfff03f1
noncomputable def c2272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2272tll c2272tlr
noncomputable def c2272trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0cffef00ff3e30fbc3e3cf8cfe
noncomputable def c2272trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33fff0cc3ff0fcf3f
noncomputable def c2272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2272trl c2272trr
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2272t⟩
theorem c2272tll_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tll.values = true := by
  decide +kernel
theorem c2272tlr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tlr.values = true := by
  decide +kernel
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2272tll c2272tlr (by decide +kernel) c2272tll_closed c2272tlr_closed
theorem c2272trl_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272trl.values = true := by
  decide +kernel
theorem c2272trr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272trr.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2272trl c2272trr (by decide +kernel) c2272trl_closed c2272trr_closed
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 21283277497
noncomputable def c2273tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1068ca0405480d35d40000000ca0405480d75ac000000006000548000180000038346000548070ab4
noncomputable def c2273tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a56001af7ca9a80037c32a56001af3c0000070697000a000e094002800048e000a3835238a9a80069bf
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329158161165) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x701c1a00180018000), (unpackWindows 4 3 5 0x2a6a02a40028000), c2273t⟩
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tl.values = true := by
  decide +kernel
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tr.values = true := by
  decide +kernel
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329158161165) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 21347277497
noncomputable def c2274tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3963281014e01ba6b00538dd14cc0000000ca040000dcb1800000000060005380001809b4e00006000538dd54a4
noncomputable def c2274tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa74806ead729e601ba2dca7980036bb29d201bab1c0028dcb38e3cda000dc74002800038e3cda0000e38000006e597
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671102749) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xdc372c0018000), (unpackWindows 5 3 5 0x14f33cda029c0028000), c2274t⟩
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tl.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tr.values = true := by
  decide +kernel
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671102749) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 21667277497
noncomputable def c2275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c2275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf3340f1f3f0ffcfff03f1
noncomputable def c2275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2275tll c2275tlr
noncomputable def c2275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfffef0cfcfe30f8f3e33f8ffe
noncomputable def c2275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33fffccc3ff0fcf3f
noncomputable def c2275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2275trl c2275trr
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2275t⟩
theorem c2275tll_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tll.values = true := by
  decide +kernel
theorem c2275tlr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tlr.values = true := by
  decide +kernel
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2275tll c2275tlr (by decide +kernel) c2275tll_closed c2275tlr_closed
theorem c2275trl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275trl.values = true := by
  decide +kernel
theorem c2275trr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275trr.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2275trl c2275trr (by decide +kernel) c2275trl_closed c2275trr_closed
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 20515277537
noncomputable def c2276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3ff0f0f3f3c03c3cf000c3c30fcc03f0
noncomputable def c2276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0cfcc3e3cf8cfe0fc4ccd3ff3ffc03c4fcd
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2276t⟩
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tl.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tr.values = true := by
  decide +kernel
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 20515277557
noncomputable def c2277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c2277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf8cfe3ff8fcd03c43f13334c3e
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2277t⟩
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tl.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tr.values = true := by
  decide +kernel
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 20515277577
noncomputable def c2278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c2278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf8cfe3ff8fcd03c43f13334c3e
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2278t⟩
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  decide +kernel
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 20643277597
noncomputable def c2279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc43fcfcf3cfcfff3cf0ffc3f3000c3c3003c3c3c
noncomputable def c2279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0c0c3c30cfcf3e33f8fcd33343cd30f8ffe
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2279t⟩
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tl.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tr.values = true := by
  decide +kernel
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 20707277597
noncomputable def c2280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfc3cf3f3cf3f0c3c0fc3ff003c0030f0c3f30f3c3c3c
noncomputable def c2280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0cfcffe0f0c0ff33f8f3e03f8fcd0fc4ccd30f83fe
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2280t⟩
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tl.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tr.values = true := by
  decide +kernel
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 21283277597
noncomputable def c2281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcfff3c3cfcf3cfc03c3cf000c3c30fcc3ff0
noncomputable def c2281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffe0fcc33f30f8f3e0fc4ccd3f34cfe
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2281t⟩
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tl.values = true := by
  decide +kernel
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tr.values = true := by
  decide +kernel
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 21347277597
noncomputable def c2282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcfff3c3cfcf3cfc03c3cf000c3c30fcc3ff0
noncomputable def c2282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffe0fcc33f30f8f3e0fc4ccd3f34cfe
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2282t⟩
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tl.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tr.values = true := by
  decide +kernel
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 21795277217
noncomputable def c2283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e0cfcccd3f34c3ef3c3ff000c3c30fcc00f1
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2283t⟩
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  decide +kernel
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 23075437237
noncomputable def c2284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc3cf00fc3ff003c3330fcc3c3000c30300cc30f0
noncomputable def c2284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c73ccf3303ccff33f0c033330cf03030c3c330cc
noncomputable def c2284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2284tll c2284tlr
noncomputable def c2284trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f3080c23f37fcdc30bff133373f1f3c43f13fc7ccd
noncomputable def c2284trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f3ffbffeccff0fe33fbf3ef0f8f3e03fbcfe
noncomputable def c2284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2284trl c2284trr
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2284t⟩
theorem c2284tll_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tll.values = true := by
  decide +kernel
theorem c2284tlr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tlr.values = true := by
  decide +kernel
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2284tll c2284tlr (by decide +kernel) c2284tll_closed c2284tlr_closed
theorem c2284trl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284trl.values = true := by
  decide +kernel
theorem c2284trr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284trr.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2284trl c2284trr (by decide +kernel) c2284trl_closed c2284trr_closed
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 23075437257
noncomputable def c2285t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0cc20c0f800f1000c0f03000c3030cd
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2285t⟩
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285t.values = true := by
  decide +kernel
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 23075437277
noncomputable def c2286t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e00cfc0002003080cc200c3000f1000c0f0300003030cd
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2286t⟩
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286t.values = true := by
  decide +kernel
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 23075437337
noncomputable def c2287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf833f0308ccd3f34c3e0c33ff00033f3000c3c30f3c00f1
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2287t⟩
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  decide +kernel
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 23075437377
noncomputable def c2288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcc3e3cf80023334fcd030830cffc000cfcc0030f0c0330f3c00f1
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2288t⟩
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  decide +kernel
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 23075437457
noncomputable def c2289tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333cf0f033cc0f3ff000f0c3cf3c3f30c3c3c3000c3030ccc33f0
noncomputable def c2289tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1f3c4ff1c3c7f3103c4cf1f0c7ffc30c7cfcfcf30fccff0f31
noncomputable def c2289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2289tll c2289tlr
noncomputable def c2289trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef30bfc2c30bf020308cc2ff37ccd3f37f0df034f0d3337c02
noncomputable def c2289trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0ff03f30fc33ffff8cfef3f80fe3cfbf3ec3f803f
noncomputable def c2289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2289trl c2289trr
noncomputable def c2289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2289tl c2289tr
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2289t⟩
theorem c2289tll_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tll.values = true := by
  decide +kernel
theorem c2289tlr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tlr.values = true := by
  decide +kernel
theorem c2289tl_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2289tll c2289tlr (by decide +kernel) c2289tll_closed c2289tlr_closed
theorem c2289trl_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289trl.values = true := by
  decide +kernel
theorem c2289trr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289trr.values = true := by
  decide +kernel
theorem c2289tr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2289trl c2289trr (by decide +kernel) c2289trl_closed c2289trr_closed
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2289tl c2289tr (by decide +kernel) c2289tl_closed c2289tr_closed
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 23075437477
noncomputable def c2290tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3cf0f003ccfc3ff0c0f3f30c3c3c3000c3030ccc3cf0
noncomputable def c2290tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc4cf103c70f1f3c7cfccff3f3cccf0f3cc3f3ffc
noncomputable def c2290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2290tll c2290tlr
noncomputable def c2290trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc2ff08cc2030b0c2f30bc023c0bfcdf334fcd300bf02
noncomputable def c2290trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f3ffbffeccff0fe33fbf3ef0f8f3e03fbcfe
noncomputable def c2290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2290trl c2290trr
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2290t⟩
theorem c2290tll_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tll.values = true := by
  decide +kernel
theorem c2290tlr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tlr.values = true := by
  decide +kernel
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2290tll c2290tlr (by decide +kernel) c2290tll_closed c2290tlr_closed
theorem c2290trl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290trl.values = true := by
  decide +kernel
theorem c2290trr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290trr.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2290trl c2290trr (by decide +kernel) c2290trl_closed c2290trr_closed
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 23075437537
noncomputable def c2291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f033c00f3c3cfcf3cf00fc3f3000c3c3003c3ff0
noncomputable def c2291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff833f30f8f3e33f8ccd3f340f13ff3ffc0fc40c2
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2291t⟩
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tl.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tr.values = true := by
  decide +kernel
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 23075437557
noncomputable def c2292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf833f0308ccd3f34c3e0cf3ff000f3f3000c3c30f3c00f1
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2292t⟩
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  decide +kernel
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 23075437577
noncomputable def c2293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf833f0308ccd3f34c3e0cf3ff000f3f3000c3c30f3c00f1
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2293t⟩
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  decide +kernel
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 23139597217
noncomputable def c2294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf3e000c0c23334fcd30f800dffc00f1fcc0030f0c0330f3c030d
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2294t⟩
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  decide +kernel
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 23203597217
noncomputable def c2295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc337300200c34c30d0c334c331003c4c031000c0f03000cc4c00d
noncomputable def c2295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc33f0300c3c03cf00c303e0c00c3cc2cc3080cc2cf30b3003
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2295t⟩
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tl.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tr.values = true := by
  decide +kernel
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 23267597217
noncomputable def c2296t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc0cc20c0f80c0300c3430cd000c0f030003c40302
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2296t⟩
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296t.values = true := by
  decide +kernel
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 23331597217
noncomputable def c2297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34fcd0c340cd3337ff003c7f3000c3c30f3c000d
noncomputable def c2297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3c300fc33f000c3030f08c3e3cf80c3
noncomputable def c2297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2297tl c2297tr
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2297t⟩
theorem c2297tl_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297tl.values = true := by
  decide +kernel
theorem c2297tr_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297tr.values = true := by
  decide +kernel
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2297tl c2297tr (by decide +kernel) c2297tl_closed c2297tr_closed
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 23459597217
noncomputable def c2298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf80030308ccd3f34c3e0037ff003c7f3000c3c30f3c030d
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2298t⟩
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  decide +kernel
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 23523597217
noncomputable def c2299tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x353d00009a9000a000f0d40006396281d4e8000143400059d6715d4cc0000a040000003281000000006000568000180314c0000a0400059c8281
noncomputable def c2299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa628000302998a0000c0805d59d674dd4f56759d3405d00789f1000c01e391405d015674dd4f4055a6e405d59d69b9d4f5675a6e753d015674d
noncomputable def c2299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24965900729) c2299tll c2299tlr
noncomputable def c2299trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x27a9baced5a000a3c73568ba9aaced5a9ea6ab3b568ba9baced5a000aeb3b488ba9800ad5a00003c44c08002800068e000aab3b48a7a9800ad5a
noncomputable def c2299trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xba9baceb6b9ea6eb3adacba9aaceb6b9ea6ab3adac002baceb6b2ea6002ad4e7a9800ab530000eb3900c000007889700003c72c6c002aaceb6b
noncomputable def c2299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 801414068834) c2299trl c2299trr
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2725559403266) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xf1c00f167580ab3ace559c00280018000), (unpackWindows 10 3 5 0x353d00ba9ea65d4f53318a6998a53140028000), c2299t⟩
theorem c2299tll_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tll.values = true := by
  decide +kernel
theorem c2299tlr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tlr.values = true := by
  decide +kernel
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24965900729) c2299tll c2299tlr (by decide +kernel) c2299tll_closed c2299tlr_closed
theorem c2299trl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299trl.values = true := by
  decide +kernel
theorem c2299trr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299trr.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 801414068834) c2299trl c2299trr (by decide +kernel) c2299trl_closed c2299trr_closed
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2725559403266) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 23587597217
noncomputable def c2300tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b288003c2d000c846f0d40668f1edd80000000ca040028003c2d019a8423760066f908dd800000000600055800018094560000600066e3c8dd8
noncomputable def c2300tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x37658f211b4dd900038e1376484211b4dd9790846d000c8de3b640037b78ed9000d8f6f0d40030078f3d376801e3cf40030f1eed9
noncomputable def c2300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 932297781) c2300tll c2300tlr
noncomputable def c2300trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x321166f6000de459bd806ea11b96201bbe46e58806ee3db962000a000163bb28800058e00003c3cc080006f1630200018f58c0806e8f0fa4a
noncomputable def c2300trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ba3c7ad4c06ea108b4b01bbe422d2c06ee3c8b4b0001ede2c6c0000f1eb1b01ba01e25e8000007879700008de2c6cdd900787c7
noncomputable def c2300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 909993718) c2300trl c2300trr
noncomputable def c2300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 951619544173) c2300tl c2300tr
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1e3d8f6fc8da11bf6f08de003c63c8f21084200018000), (unpackWindows 6 3 5 0x6e9bb2eca200180028000), c2300t⟩
theorem c2300tll_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300tll.values = true := by
  decide +kernel
theorem c2300tlr_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300tlr.values = true := by
  decide +kernel
theorem c2300tl_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 932297781) c2300tll c2300tlr (by decide +kernel) c2300tll_closed c2300tlr_closed
theorem c2300trl_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300trl.values = true := by
  decide +kernel
theorem c2300trr_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300trr.values = true := by
  decide +kernel
theorem c2300tr_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 909993718) c2300trl c2300trr (by decide +kernel) c2300trl_closed c2300trr_closed
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 951619544173) c2300tl c2300tr (by decide +kernel) c2300tl_closed c2300tr_closed
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 23651597217
noncomputable def c2301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf80030308ccd3f34c3e0037ff003c7f3000c3c30f3c030d
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2301t⟩
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  decide +kernel
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 23779597217
noncomputable def c2302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10037cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf3e00cc3333f340c20334ccd0f34c3e
noncomputable def c2302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2302tl c2302tr
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2302t⟩
theorem c2302tl_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tl.values = true := by
  decide +kernel
theorem c2302tr_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tr.values = true := by
  decide +kernel
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2302tl c2302tr (by decide +kernel) c2302tl_closed c2302tr_closed
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 23843597217
noncomputable def c2303tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc433313ccc7c031000c0f030300c7f031
noncomputable def c2303tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00b30cdcc00bc30df0034030d30c3430cd
noncomputable def c2303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2303tll c2303tlr
noncomputable def c2303trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cffcc20c0fb3cc2fc3080cc20f308fcc2
noncomputable def c2303trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cfc033f30cfcfc33030cc3c33cf0cffc33
noncomputable def c2303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c2303trl c2303trr
noncomputable def c2303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61634) c2303tl c2303tr
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2303t⟩
theorem c2303tll_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tll.values = true := by
  decide +kernel
theorem c2303tlr_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tlr.values = true := by
  decide +kernel
theorem c2303tl_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2303tll c2303tlr (by decide +kernel) c2303tll_closed c2303tlr_closed
theorem c2303trl_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303trl.values = true := by
  decide +kernel
theorem c2303trr_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303trr.values = true := by
  decide +kernel
theorem c2303tr_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c2303trl c2303trr (by decide +kernel) c2303trl_closed c2303trr_closed
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61634) c2303tl c2303tr (by decide +kernel) c2303tl_closed c2303tr_closed
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 23907597217
noncomputable def c2304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc080cc20cc0830cdcc334f30230c37c0f100c3400f1000c0f030303c7c30d
noncomputable def c2304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33ff0cfffc33cf0ccfc3300cff303e030cffcc2cf308fcc20c0f83c33
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2304t⟩
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tl.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tr.values = true := by
  decide +kernel
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 24163597217
noncomputable def c2305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf80330308ccd3f34c3e0037ff003c7f3000c3c30f3c030d
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2305t⟩
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  decide +kernel
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 24227597217
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf80330308ccd3f34c3e0037ff003c7f3000c3c30f3c030d
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 24291597217
noncomputable def c2307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc340f10037cf000c3c30fcc3ff0
noncomputable def c2307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f30fccf3e3f340c230f8033
noncomputable def c2307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2307tl c2307tr
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2307t⟩
theorem c2307tl_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tl.values = true := by
  decide +kernel
theorem c2307tr_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tr.values = true := by
  decide +kernel
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2307tl c2307tr (by decide +kernel) c2307tl_closed c2307tr_closed
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 23459757217
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc33e3cf8303030803e33343cd3f34c3e
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 23651757217
noncomputable def c2309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10337cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf3e000c30300f8c3e0f34fcd030833e
noncomputable def c2309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2309tl c2309tr
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2309t⟩
theorem c2309tl_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tl.values = true := by
  decide +kernel
theorem c2309tr_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tr.values = true := by
  decide +kernel
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2309tl c2309tr (by decide +kernel) c2309tl_closed c2309tr_closed
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 23779757217
noncomputable def c2310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc33e3cf8333030803e33343cd3f34c3e
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2310t⟩
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tl.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tr.values = true := by
  decide +kernel
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 24163757217
noncomputable def c2311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc33e3cf8333030803e33343cd3f34c3e
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2311t⟩
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tl.values = true := by
  decide +kernel
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tr.values = true := by
  decide +kernel
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 24227757217
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc33e3cf8333030803e33343cd3f34c3e
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 24291757217
noncomputable def c2313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10337cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30cfcf3e0ccc0f300f8c3e0f34fcd030833e
noncomputable def c2313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2313tl c2313tr
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2313t⟩
theorem c2313tl_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313tl.values = true := by
  decide +kernel
theorem c2313tr_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313tr.values = true := by
  decide +kernel
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2313tl c2313tr (by decide +kernel) c2313tl_closed c2313tr_closed
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 23075917217
noncomputable def c2314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfcc3e3f340c23cfbff003c7f3000c3c30f3c0ccd
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2314t⟩
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  decide +kernel
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 23076237217
noncomputable def c2315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0cfc0c23334fcd30fbcf0ffc033000c3c30fcc00f1
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2315t⟩
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  decide +kernel
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 23140397217
noncomputable def c2316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30dffc033103c7f3000c3c300cc3cf0
noncomputable def c2316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e000cfc23f340c23308c3e
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2316t⟩
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tl.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tr.values = true := by
  decide +kernel
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 23204397217
noncomputable def c2317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3433103c400df3c3ff000c3c30fcc0031
noncomputable def c2317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc3e3cf80030308cc23f34c023c08fc2
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2317t⟩
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tl.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tr.values = true := by
  decide +kernel
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 23268397217
noncomputable def c2318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d333433103c400df3c3ff000c3c30fcc0031
noncomputable def c2318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcfc230f8f3e3c080c20008c020c08cc2
noncomputable def c2318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2318tl c2318tr
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2318t⟩
theorem c2318tl_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tl.values = true := by
  decide +kernel
theorem c2318tr_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tr.values = true := by
  decide +kernel
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2318tl c2318tr (by decide +kernel) c2318tl_closed c2318tr_closed
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 23332397217
noncomputable def c2319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x308cc20c34ccd3f37ff00cc7f3000c3c30f3c00f1
noncomputable def c2319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3c300fc33f000c3033f08c3e3cf80c3
noncomputable def c2319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2319tl c2319tr
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2319t⟩
theorem c2319tl_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tl.values = true := by
  decide +kernel
theorem c2319tr_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tr.values = true := by
  decide +kernel
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2319tl c2319tr (by decide +kernel) c2319tl_closed c2319tr_closed
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 23460397217
noncomputable def c2320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3433103c7cf000c3c30fcc3ff0
noncomputable def c2320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e000cfc23f340c23308c3e
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2320t⟩
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320tl.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320tr.values = true := by
  decide +kernel
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 23524397217
noncomputable def c2321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3433103c400df3c3ff000c3c30fcc0031
noncomputable def c2321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc3e3cf80030308cc23f34c023c08fc2
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2321t⟩
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tl.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tr.values = true := by
  decide +kernel
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 23588397217
noncomputable def c2322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d333433103c400df3c3ff000c3c30fcc0031
noncomputable def c2322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc3e3cf80030308cc20008c023c08fc2
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2322t⟩
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tl.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tr.values = true := by
  decide +kernel
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 23652397217
noncomputable def c2323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3433103c7cf000c3c30fcc3ff0
noncomputable def c2323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e000cfc23f340c23308c3e
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2323t⟩
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tl.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tr.values = true := by
  decide +kernel
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 23780397217
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c430d3fc3ff00cc7f3033c3c3000c0c303cc3cf0
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cfcc3e3cf80330308cc233343cd3f34fc2
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 23844397217
noncomputable def c2325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0d3334c0d3cc40f10c37ff030c7f3000c3c30f3c0331
noncomputable def c2325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f30f8f3e00cfcc23f080c2f00bf02330bfc2
noncomputable def c2325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2325tl c2325tr
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2325t⟩
theorem c2325tl_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tl.values = true := by
  decide +kernel
theorem c2325tr_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tr.values = true := by
  decide +kernel
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2325tl c2325tr (by decide +kernel) c2325tl_closed c2325tr_closed
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 23908397217
noncomputable def c2326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1003430df3c3ff000c3c30fcc0331
noncomputable def c2326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30f8f3e00cccc23008f020308fc2
noncomputable def c2326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2326tl c2326tr
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2326t⟩
theorem c2326tl_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tl.values = true := by
  decide +kernel
theorem c2326tr_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tr.values = true := by
  decide +kernel
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2326tl c2326tr (by decide +kernel) c2326tl_closed c2326tr_closed
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 24164397217
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3433103c7cf000c3c30fcc3ff0
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e00ccfc23f340c23308c3e
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 24228397217
noncomputable def c2328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3433103c7cf000c3c30fcc3ff0
noncomputable def c2328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e00ccfc23f340c23308c3e
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2328t⟩
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tl.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tr.values = true := by
  decide +kernel
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 24292397217
noncomputable def c2329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0cc40f10c37cf000c3c30fcc3ff0
noncomputable def c2329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f00cc0f30fccc3e0308cc23f08f3e
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2329t⟩
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tl.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tr.values = true := by
  decide +kernel
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 23076557217
noncomputable def c2330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf833f03080020c08c3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2330t⟩
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  decide +kernel
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 23204717217
noncomputable def c2331tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd3ffc000f1033c4fcf0000c0f0303c3c0f3f0
noncomputable def c2331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc030300cfc333e0ff340cc20c0f83f3e
noncomputable def c2331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2331tl c2331tr
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2331t⟩
theorem c2331tl_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331tl.values = true := by
  decide +kernel
theorem c2331tr_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331tr.values = true := by
  decide +kernel
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2331tl c2331tr (by decide +kernel) c2331tl_closed c2331tr_closed
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 23268717217
noncomputable def c2332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c33f30f80c20f08f3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2332t⟩
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  decide +kernel
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 23332717217
noncomputable def c2333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203c4ccd3f37cf000c3c30fcc3ff0
noncomputable def c2333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0c330f8f3e0c0c3c3
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2333t⟩
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tl.values = true := by
  decide +kernel
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tr.values = true := by
  decide +kernel
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 23460717217
noncomputable def c2334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030cfcc3e3f340c23cfbff003c7f3000c3c30f3c0ccd
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2334t⟩
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  decide +kernel
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 23524717217
noncomputable def c2335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333403103c7cf000c3c30fcc3ff0
noncomputable def c2335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc30300fcc3e3008f020308f3e
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2335t⟩
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tl.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tr.values = true := by
  decide +kernel
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 23588717217
noncomputable def c2336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f000c30330f80020308f3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2336t⟩
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  decide +kernel
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 23652717217
noncomputable def c2337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c33f3cf80c230f80033337ff003c7f3000c3c30f3c0fcd
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2337t⟩
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  decide +kernel
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 23780717217
noncomputable def c2338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf3e0ccc0c20f34fcd30f80f13fc3ff033c0030f0c3f30f3c0ccd
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2338t⟩
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  decide +kernel
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 23908717217
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf83333f080c23308c3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 24164717217
noncomputable def c2340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfcc3e3f340c23cfbff003c7f3000c3c30f3c0ccd
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2340t⟩
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  decide +kernel
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 24228717217
noncomputable def c2341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfcc3e3f340c23cfbff003c7f3000c3c30f3c0ccd
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2341t⟩
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  decide +kernel
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 24292717217
noncomputable def c2342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f03cc3f33cf80c230f83333337ff003c7f3000c3c30f3c0fcd
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2342t⟩
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  decide +kernel
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 23077037237
noncomputable def c2343tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc3cf00fc3ff003c3330fcc3c3000c30300cc30f0
noncomputable def c2343tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c73ccf3303ccff33f0c033330cf03030c3c330cc
noncomputable def c2343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2343tll c2343tlr
noncomputable def c2343trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c80f23f37fcdc3cbff133373f1f3c43f13fc7ccd
noncomputable def c2343trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f3ffbffeccff0fe33fbf3ef0f8f3e03fbcfe
noncomputable def c2343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2343trl c2343trr
noncomputable def c2343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2343tl c2343tr
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2343t⟩
theorem c2343tll_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tll.values = true := by
  decide +kernel
theorem c2343tlr_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tlr.values = true := by
  decide +kernel
theorem c2343tl_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2343tll c2343tlr (by decide +kernel) c2343tll_closed c2343tlr_closed
theorem c2343trl_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343trl.values = true := by
  decide +kernel
theorem c2343trr_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343trr.values = true := by
  decide +kernel
theorem c2343tr_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2343trl c2343trr (by decide +kernel) c2343trl_closed c2343trr_closed
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2343tl c2343tr (by decide +kernel) c2343tl_closed c2343tr_closed
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 23077037257
noncomputable def c2344tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc334c0f1f03c430cd3cc33f30c000c0f0300cc3000f1
noncomputable def c2344tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33fcc0f8033f30cfffcf20f3cb3cf23f3c8303e
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2344t⟩
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tl.values = true := by
  decide +kernel
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tr.values = true := by
  decide +kernel
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 23077037337
noncomputable def c2345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f30f8f3e3f340f133340f23033ff00033f3000c3c30f3c0f0c
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2345t⟩
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  decide +kernel
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 23077037397
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf803f03c8ccd3f34c3e3c33ff03033f3000c3c30f3c00f1
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 23077037437
noncomputable def c2347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf833f03c8ccd3f34c3e3cf3ff030f3f3000c3c30f3c00f1
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2347t⟩
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  decide +kernel
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 23077037457
noncomputable def c2348tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c2348tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d3337cf1f0c7f3103c7ff1
noncomputable def c2348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2348tll c2348tlr
noncomputable def c2348trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0f80f2ff37c32fccbcf2
noncomputable def c2348trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe03f8cfef3f8c3f
noncomputable def c2348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2348trl c2348trr
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2348t⟩
theorem c2348tll_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tll.values = true := by
  decide +kernel
theorem c2348tlr_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tlr.values = true := by
  decide +kernel
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2348tll c2348tlr (by decide +kernel) c2348tll_closed c2348tlr_closed
theorem c2348trl_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348trl.values = true := by
  decide +kernel
theorem c2348trr_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348trr.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2348trl c2348trr (by decide +kernel) c2348trl_closed c2348trr_closed
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 23077037477
noncomputable def c2349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f340f1f3f3ffc3334f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c2349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3f80fe33fbffe3cf8c3ef0fbcf2fcc80f2ffcbf3e
noncomputable def c2349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2349tl c2349tr
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2349t⟩
theorem c2349tl_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tl.values = true := by
  decide +kernel
theorem c2349tr_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tr.values = true := by
  decide +kernel
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2349tl c2349tr (by decide +kernel) c2349tl_closed c2349tr_closed
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 23077037537
noncomputable def c2350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f03f0ffc3f3000c3c30f3c0c3c
noncomputable def c2350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff833f30f8f3e33f8ccd3f340f13ff3ffc0fc40f2
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2350t⟩
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tl.values = true := by
  decide +kernel
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tr.values = true := by
  decide +kernel
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 23077037577
noncomputable def c2351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf80fe03c8ccd3f34c3e3cf3ff030f3f3000c3c30f3c00f1
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2351t⟩
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  decide +kernel
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 23077037597
noncomputable def c2352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc30f0f3c33f3cf000c3c30fcc3ff0
noncomputable def c2352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3cf833f03fc3f23334fcd03c8c3e
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2352t⟩
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tl.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tr.values = true := by
  decide +kernel
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 23077197217
noncomputable def c2353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf803f03c8ccd3f34c3e3037ff003c7f3000c3c30f3c0f0d
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2353t⟩
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  decide +kernel
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 23077357217
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf833f3f340f230fbff003c7f3000c3c30f3c0ccd
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 23077517237
noncomputable def c2355tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc3cf00fc3ff003c3330fcc3c3000c30300cc30f0
noncomputable def c2355tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4cf1ff303cccf300f1c333f0c033330cf03030c3c33ccc
noncomputable def c2355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2355tll c2355tlr
noncomputable def c2355trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3e33c80f2c3cbcf23f34ccdf334ff10fc73f1ffc7fcd
noncomputable def c2355trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f30ffc3fccffcfe3ffb0fefcf80fe33fbffe
noncomputable def c2355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2355trl c2355trr
noncomputable def c2355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2355tl c2355tr
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2355t⟩
theorem c2355tll_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tll.values = true := by
  decide +kernel
theorem c2355tlr_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tlr.values = true := by
  decide +kernel
theorem c2355tl_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2355tll c2355tlr (by decide +kernel) c2355tll_closed c2355tlr_closed
theorem c2355trl_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355trl.values = true := by
  decide +kernel
theorem c2355trr_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355trr.values = true := by
  decide +kernel
theorem c2355tr_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2355trl c2355trr (by decide +kernel) c2355trl_closed c2355trr_closed
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2355tl c2355tr (by decide +kernel) c2355tl_closed c2355tr_closed
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 23077517257
noncomputable def c2356tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c8fcf2033c830cdcc3343cf2303c7f30c003c4330c000c0f0303cc33c0f1
noncomputable def c2356tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33ffccffc33f00cfcc33f0ccff3cfe3f3f80cfe0c0fb303e0f3fbfcfe
noncomputable def c2356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c2356tl c2356tr
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2356t⟩
theorem c2356tl_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356tl.values = true := by
  decide +kernel
theorem c2356tr_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356tr.values = true := by
  decide +kernel
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c2356tl c2356tr (by decide +kernel) c2356tl_closed c2356tr_closed
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 23077517337
noncomputable def c2357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10030c0c3c33cf000c3c30fcc3ff0
noncomputable def c2357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfcf3e3f340f230f80fe
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2357t⟩
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tl.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tr.values = true := by
  decide +kernel
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 23077517397
noncomputable def c2358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3030f0c03c7cf000c3c30fcc3ff0
noncomputable def c2358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfc0fe03c8c3e3cf803f
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2358t⟩
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tl.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tr.values = true := by
  decide +kernel
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 23077517437
noncomputable def c2359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c2359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfcf3e3f340f230f80fe
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2359t⟩
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tl.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tr.values = true := by
  decide +kernel
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 23077517457
noncomputable def c2360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd3c33400f13c3c7f0f10ccf0f33c000c0f030fc0c3f33c
noncomputable def c2360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfffcfe00cfc333f033f83cfe033c8303efc0f8fcfe
noncomputable def c2360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2360tl c2360tr
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2360t⟩
theorem c2360tl_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360tl.values = true := by
  decide +kernel
theorem c2360tr_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360tr.values = true := by
  decide +kernel
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2360tl c2360tr (by decide +kernel) c2360tl_closed c2360tr_closed
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 23077517537
noncomputable def c2361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fc03f0f3cfcf0cfc30f03f0ffc3f3000c3c30f3c3c3c
noncomputable def c2361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3f3ff80fe33f8c3f30f8fcd03c83f1fff00f13334f3e
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2361t⟩
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tl.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tr.values = true := by
  decide +kernel
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 23077517577
noncomputable def c2362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c2362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfcf3e3f340f230f80fe
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2362t⟩
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tl.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tr.values = true := by
  decide +kernel
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 23077517597
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcd33f0ffc03c7ff030f3f3000c3c30f3c0f3c
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3cfc0ff33fc3fe30fcf3e0fc8c3e03f833f
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
