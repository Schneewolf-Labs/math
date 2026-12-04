import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part144
noncomputable def c1466M : Machine 4 := unpackMachine4 8067188457
noncomputable def c1466tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccc0c0303f0ccc3303f30000c3303003cc33f30
noncomputable def c1466tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf4cff1300f40cf1cff30c031003c4c3f1
noncomputable def c1466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c1466tll c1466tlr
noncomputable def c1466trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2cc3c83cf2cf3c8cffd033f4ccfd30ff430f2
noncomputable def c1466trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc3cf03f3c0fc3ccfc83ff2cffc803cf
noncomputable def c1466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1466trl c1466trr
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1466t⟩
theorem c1466tll_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tll.values = true := by
  decide +kernel
theorem c1466tlr_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tlr.values = true := by
  decide +kernel
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c1466tll c1466tlr (by decide +kernel) c1466tll_closed c1466tlr_closed
theorem c1466trl_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466trl.values = true := by
  decide +kernel
theorem c1466trr_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466trr.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1466trl c1466trr (by decide +kernel) c1466trl_closed c1466trr_closed
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 8131188457
noncomputable def c1467tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3303ff00c0303f0c0fcc33f30000c3303003cc033f0
noncomputable def c1467tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf4c3f133fc4c03d03cc400f1ccf333fcc300c40cf1
noncomputable def c1467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c1467tll c1467tlr
noncomputable def c1467trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcb30f20f3cb3cf203ff4cffd033f4ccfd30ff430f2
noncomputable def c1467trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3f3ff2ccfc80ff20ffc80fc3
noncomputable def c1467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1467trl c1467trr
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1467t⟩
theorem c1467tll_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tll.values = true := by
  decide +kernel
theorem c1467tlr_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tlr.values = true := by
  decide +kernel
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c1467tll c1467tlr (by decide +kernel) c1467tll_closed c1467tlr_closed
theorem c1467trl_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467trl.values = true := by
  decide +kernel
theorem c1467trr_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467trr.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1467trl c1467trr (by decide +kernel) c1467trl_closed c1467trr_closed
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 8195188457
noncomputable def c1468tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ccfc33300c0cc33330c0fcc33f30000c3303003cc0300c
noncomputable def c1468tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff1300f40cf1333c4c3f1300c400f1cf33333cccff30c0f1
noncomputable def c1468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c1468tll c1468tlr
noncomputable def c1468trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f20f3c8033203cc830f2333f4c3fd33cf4c0fd033f4cffd
noncomputable def c1468trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3c0fc300f3cc3cf0ffcb3ff200fc833f2ccfc80cc3
noncomputable def c1468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1468trl c1468trr
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1468t⟩
theorem c1468tll_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468tll.values = true := by
  decide +kernel
theorem c1468tlr_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468tlr.values = true := by
  decide +kernel
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c1468tll c1468tlr (by decide +kernel) c1468tll_closed c1468tlr_closed
theorem c1468trl_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468trl.values = true := by
  decide +kernel
theorem c1468trr_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468trr.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1468trl c1468trr (by decide +kernel) c1468trl_closed c1468trr_closed
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 8259188457
noncomputable def c1469tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0c0fc3333f0cffc0300c03cc03f30000c33030cf0c33f30
noncomputable def c1469tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff1300f400f1033c4c3f1300c4cc31cf33333cccff30cf31
noncomputable def c1469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c1469tll c1469tlr
noncomputable def c1469trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf200fc830f2cc3c83cf2333f4c3fd33cf4c0fd033f4cffd
noncomputable def c1469trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3c0fc300f3cc3cf0000c0c03ccfc83ff2cffc80f03
noncomputable def c1469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1469trl c1469trr
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 4 3 2 0xcc3300), c1469t⟩
theorem c1469tll_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469tll.values = true := by
  decide +kernel
theorem c1469tlr_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469tlr.values = true := by
  decide +kernel
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c1469tll c1469tlr (by decide +kernel) c1469tll_closed c1469tlr_closed
theorem c1469trl_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469trl.values = true := by
  decide +kernel
theorem c1469trr_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469trr.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1469trl c1469trr (by decide +kernel) c1469trl_closed c1469trr_closed
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 8387188457
noncomputable def c1470tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccc0c0303f0ccc3303f30000c3303003cc33f30
noncomputable def c1470tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03d033c4c3f133fc4c031ccf303fcccff3000f1
noncomputable def c1470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1470tll c1470tlr
noncomputable def c1470trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf20c3cb30f20f3c8c3fd303f40cfd333f4cffd
noncomputable def c1470trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3f3ff20cfcb33f20ffc80ff3
noncomputable def c1470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1470trl c1470trr
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1470t⟩
theorem c1470tll_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tll.values = true := by
  decide +kernel
theorem c1470tlr_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tlr.values = true := by
  decide +kernel
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1470tll c1470tlr (by decide +kernel) c1470tll_closed c1470tlr_closed
theorem c1470trl_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470trl.values = true := by
  decide +kernel
theorem c1470trr_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470trr.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1470trl c1470trr (by decide +kernel) c1470trl_closed c1470trr_closed
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 8579188457
noncomputable def c1471tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cc0f3300f0c0fc3030cc0fcc33f30000c3303003cc0300c
noncomputable def c1471tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff133fc40cf100fc4c3f1cff30c0310cf3333cc0ff3000f1
noncomputable def c1471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c1471tll c1471tlr
noncomputable def c1471trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf200fc830f2cc3c83cf2333f4c3fd33cf4c0fd033f4cffd
noncomputable def c1471trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c33cf03f3ccfcf03fcc03cfccfc83ff2cffc8c3cf
noncomputable def c1471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1471trl c1471trr
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1471t⟩
theorem c1471tll_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tll.values = true := by
  decide +kernel
theorem c1471tlr_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tlr.values = true := by
  decide +kernel
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c1471tll c1471tlr (by decide +kernel) c1471tll_closed c1471tlr_closed
theorem c1471trl_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471trl.values = true := by
  decide +kernel
theorem c1471trr_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471trr.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1471trl c1471trr (by decide +kernel) c1471trl_closed c1471trr_closed
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 8707188457
noncomputable def c1472tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf330300c0fc3330cc0fcc33f30000c3303003cc00ff0
noncomputable def c1472tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff1033c4c3f103fc4c031ccf303fcccff3000f1
noncomputable def c1472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1472tll c1472tlr
noncomputable def c1472trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c830f2cc3c83cf2333f4c3fd33cf4c0fd033f4cffd
noncomputable def c1472trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3f3ff20cfcb33f20ffc80ff3
noncomputable def c1472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1472trl c1472trr
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1472t⟩
theorem c1472tll_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tll.values = true := by
  decide +kernel
theorem c1472tlr_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tlr.values = true := by
  decide +kernel
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1472tll c1472tlr (by decide +kernel) c1472tll_closed c1472tlr_closed
theorem c1472trl_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472trl.values = true := by
  decide +kernel
theorem c1472trr_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472trr.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1472trl c1472trr (by decide +kernel) c1472trl_closed c1472trr_closed
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 8771188457
noncomputable def c1473tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf303f0ccc3333ccc0fcc33f30000c3303003cc0300c
noncomputable def c1473tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03d30fc40ff133fc400f10ff333fcc300c40cf1
noncomputable def c1473tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c1473tll c1473tlr
noncomputable def c1473trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf20c3cb30f20f3c8c3fd303f40cfd333f4cffd
noncomputable def c1473trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3f3ff20cfcb33f20ffc80ff3
noncomputable def c1473tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1473trl c1473trr
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1473t⟩
theorem c1473tll_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tll.values = true := by
  decide +kernel
theorem c1473tlr_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tlr.values = true := by
  decide +kernel
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c1473tll c1473tlr (by decide +kernel) c1473tll_closed c1473tlr_closed
theorem c1473trl_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473trl.values = true := by
  decide +kernel
theorem c1473trr_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473trr.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1473trl c1473trr (by decide +kernel) c1473trl_closed c1473trr_closed
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 8835188457
noncomputable def c1474tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccc0c0303f0ccc3303f30000c3303003cc33f30
noncomputable def c1474tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd33fc4c03d33cf40cf1cff30c031003c4c3f1
noncomputable def c1474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c1474tll c1474tlr
noncomputable def c1474trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f20f3cb3cf200fc830f2333f4c3fd33ff730f2
noncomputable def c1474trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc3cf03f3c0ff303fc83ff2cffc803cf
noncomputable def c1474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1474trl c1474trr
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1474t⟩
theorem c1474tll_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tll.values = true := by
  decide +kernel
theorem c1474tlr_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tlr.values = true := by
  decide +kernel
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c1474tll c1474tlr (by decide +kernel) c1474tll_closed c1474tlr_closed
theorem c1474trl_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474trl.values = true := by
  decide +kernel
theorem c1474trr_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474trr.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1474trl c1474trr (by decide +kernel) c1474trl_closed c1474trr_closed
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 8899188457
noncomputable def c1475tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccc0c0303f0ccc3303f30000c3303003cc33f30
noncomputable def c1475tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf4cff1300f40cf1cff30c031003c4c3f1
noncomputable def c1475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c1475tll c1475tlr
noncomputable def c1475trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2cc3c83cf2cf3c8cffd033f4ccfd30ff430f2
noncomputable def c1475trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc3cf03f3c0ff3ccfc83ff2cffc803cf
noncomputable def c1475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1475trl c1475trr
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1475t⟩
theorem c1475tll_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tll.values = true := by
  decide +kernel
theorem c1475tlr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tlr.values = true := by
  decide +kernel
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c1475tll c1475tlr (by decide +kernel) c1475tll_closed c1475tlr_closed
theorem c1475trl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475trl.values = true := by
  decide +kernel
theorem c1475trr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475trr.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1475trl c1475trr (by decide +kernel) c1475trl_closed c1475trr_closed
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 9027188457
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3100f300fcc300c43ff0000c330300cfc0300c
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0cfc80ff203f0c0ffd003f4c0fd00ff403f2
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 9091188457
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf03fc80fc303ff4c0fd00ff433f203cc4300c300c433f0000c330300ffc000f1
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 9219188457
noncomputable def c1478t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf03f0c03cf0cfc8c0fd03ff40ff203cc4300c300c433f0000c330300ffc000f1
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1478t⟩
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478t.values = true := by
  decide +kernel
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 9411188457
noncomputable def c1479t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c0fcf0cfc8c0fd03ff40ff203cc4300c300c433f0000c330300ffc000f1
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1479t⟩
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479t.values = true := by
  decide +kernel
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 9475188457
noncomputable def c1480tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c03103cc43ff0000c330300cfc0300c
noncomputable def c1480tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c0cc303f0c33f203ff4033203cc80ff2
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1480t⟩
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480tl.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480tr.values = true := by
  decide +kernel
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 9539188457
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc3103cc43c0ccffc0300c300c433f0ccfc33c30000c33030cfcc03ff0
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc303f3c0c030ffc8000303c0ccffd0cfc8ccfd003c4c0fd03ff40ff2
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 9667188457
noncomputable def c1482tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf310cf303fcc300c43ff0000c330300cfc0300c
noncomputable def c1482tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf03fc83ff203fcccffd303f4c3fd03ff433f2
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1482t⟩
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tl.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tr.values = true := by
  decide +kernel
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 9859188457
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3d303f40f31003c4033d0ffc0300c000c330300cfc0c031
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c3ccf0cf3c0fcf00fcc0ff3033c833f203fc830cf
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 9987188457
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc433cc0ff30c03103fc03ff0000c330300cfc0300c
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c0ff20ffc80ff303ff4cffd03fc4c0fd30ff433f2
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 10051188457
noncomputable def c1485tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43fcc300c40f310ffc0300c000c330300cfc033cc
noncomputable def c1485tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf03fc83ff203fcccffd303f4c3fd03ff433f2
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1485t⟩
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tl.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tr.values = true := by
  decide +kernel
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 10115188457
noncomputable def c1486t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc0fcf0cfc8c0fd03ff40ff203cc4300c300c433f0000c330300ffc000f1
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1486t⟩
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486t.values = true := by
  decide +kernel
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 10179188457
noncomputable def c1487t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc0fcf0cfc8c0fd03ff40ff203cc4300c300c433f0000c330300ffc000f1
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1487t⟩
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487t.values = true := by
  decide +kernel
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 10307188457
noncomputable def c1488tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccc33330c303030c3c30ff00030f3000c0c3033c300c
noncomputable def c1488tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc403d03c70f10fc70310cc4fcc0f333cc00c7331
noncomputable def c1488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1488tll c1488tlr
noncomputable def c1488trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf2ccc8f3203c83fdcff40fd0cf733dc3f4332
noncomputable def c1488trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3f0c0cfc33ccc30f0c0c3cfc8ff2c30f3c3
noncomputable def c1488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1488trl c1488trr
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1488t⟩
theorem c1488tll_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tll.values = true := by
  decide +kernel
theorem c1488tlr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tlr.values = true := by
  decide +kernel
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1488tll c1488tlr (by decide +kernel) c1488tll_closed c1488tlr_closed
theorem c1488trl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488trl.values = true := by
  decide +kernel
theorem c1488trr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488trr.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1488trl c1488trr (by decide +kernel) c1488trl_closed c1488trr_closed
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 10371188457
noncomputable def c1489tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1489tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd0cf733d03f403d03c70f1cfc703d
noncomputable def c1489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1489tll c1489tlr
noncomputable def c1489trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8cf20fcb3f23cc80f2cff4332cccb0f2
noncomputable def c1489trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f3c3c30ccc30f0cfc3
noncomputable def c1489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1489trl c1489trr
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1489t⟩
theorem c1489tll_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tll.values = true := by
  decide +kernel
theorem c1489tlr_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tlr.values = true := by
  decide +kernel
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1489tll c1489tlr (by decide +kernel) c1489tll_closed c1489tlr_closed
theorem c1489trl_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489trl.values = true := by
  decide +kernel
theorem c1489trr_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489trr.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1489trl c1489trr (by decide +kernel) c1489trl_closed c1489trr_closed
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 10499188457
noncomputable def c1490tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3031ccc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1490tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c83fdcff4032ccf40fdc3c73f1c0f70fd
noncomputable def c1490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1490tll c1490tlr
noncomputable def c1490trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330cff2030f0c333c83f20ccb3323ccb3f2
noncomputable def c1490trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfc03c30fcf0cfc3003f30f
noncomputable def c1490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c1490trl c1490trr
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1490t⟩
theorem c1490tll_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tll.values = true := by
  decide +kernel
theorem c1490tlr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tlr.values = true := by
  decide +kernel
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1490tll c1490tlr (by decide +kernel) c1490tll_closed c1490tlr_closed
theorem c1490trl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490trl.values = true := by
  decide +kernel
theorem c1490trr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490trr.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c1490trl c1490trr (by decide +kernel) c1490trl_closed c1490trr_closed
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 10627188457
noncomputable def c1491tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf33333cc0fc333f0ccc333300c0cc300330000c330300c033330c
noncomputable def c1491tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3d303f4cff1300f4c33d033c4ccf1300c400f1303c4c3f1
noncomputable def c1491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c1491tll c1491tlr
noncomputable def c1491trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f20f3c83f32cfcc830f20cccb333230ff4cffd00cc80f32
noncomputable def c1491trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3ccccf00f3cc3cfcffc80cc30cfcb33f20ffc80ccf
noncomputable def c1491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1491trl c1491trr
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1491t⟩
theorem c1491tll_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491tll.values = true := by
  decide +kernel
theorem c1491tlr_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491tlr.values = true := by
  decide +kernel
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c1491tll c1491tlr (by decide +kernel) c1491tll_closed c1491tlr_closed
theorem c1491trl_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491trl.values = true := by
  decide +kernel
theorem c1491trr_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491trr.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1491trl c1491trr (by decide +kernel) c1491trl_closed c1491trr_closed
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 10691188457
noncomputable def c1492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc4300c300c403310f3c033f0000c330300c3c03ff0
noncomputable def c1492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf03fc80cc303f0c0f32303f403fd03ff433f2
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1492t⟩
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tl.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tr.values = true := by
  decide +kernel
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 10755188457
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc303f3c033203cc833f2300c400f1000c330300c030c0fd
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 10819188457
noncomputable def c1494tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc40f13330fccc0c4ff03030f3000c0c3033c0f0c
noncomputable def c1494tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb33200cb03230cb0fd0ff733dcfc703d03f73fd
noncomputable def c1494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1494tll c1494tlr
noncomputable def c1494trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c30c0f3033c0c003c00f3f233c83f23fc8c03
noncomputable def c1494trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf003f00f0f0f3c33f0c30f
noncomputable def c1494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1494trl c1494trr
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1494t⟩
theorem c1494tll_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tll.values = true := by
  decide +kernel
theorem c1494tlr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tlr.values = true := by
  decide +kernel
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1494tll c1494tlr (by decide +kernel) c1494tll_closed c1494tlr_closed
theorem c1494trl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494trl.values = true := by
  decide +kernel
theorem c1494trr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494trr.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1494trl c1494trr (by decide +kernel) c1494trl_closed c1494trr_closed
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 10947188457
noncomputable def c1495tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cccccf303f0ccfc3330cccc030330c000c330300c033330c
noncomputable def c1495tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd333f4c03d30cf4cf3d333c4c3f1300c400f1303c4cff1
noncomputable def c1495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c1495tll c1495tlr
noncomputable def c1495trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf2cf3cb3f320c3cb30f2cccc80f3233ff403320ccc83f32
noncomputable def c1495trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3c03cf30f3c0fcf033cc0ccfccfc83ff2cffc8cccf
noncomputable def c1495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1495trl c1495trr
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1495t⟩
theorem c1495tll_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495tll.values = true := by
  decide +kernel
theorem c1495tlr_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495tlr.values = true := by
  decide +kernel
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c1495tll c1495tlr (by decide +kernel) c1495tll_closed c1495tlr_closed
theorem c1495trl_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495trl.values = true := by
  decide +kernel
theorem c1495trr_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495trr.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1495trl c1495trr (by decide +kernel) c1495trl_closed c1495trr_closed
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 11267188457
noncomputable def c1496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff10ff30c031003c4300c000c3303000fc033cc
noncomputable def c1496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c3ff2033cc0f32333f4c3fd33ff433f2
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1496t⟩
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tl.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tr.values = true := by
  decide +kernel
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 11331188457
noncomputable def c1497tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03d300c400f100fc430cc000c330300c0303ccc
noncomputable def c1497tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c0cf300f3c3cf2303f40f320c3c833f2
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1497t⟩
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497tl.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497tr.values = true := by
  decide +kernel
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 11395188457
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff303f3c0ff200fc833f2033cc00f1303f4300c000c33030300c40f32
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 11459188457
noncomputable def c1499tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1499tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f733d03f73f1ccc40f1c3c703d
noncomputable def c1499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1499tll c1499tlr
noncomputable def c1499trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30fcb3f23fc8f32cff4332ccc8cf2
noncomputable def c1499trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cff333cc3f3cfcc0cf
noncomputable def c1499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1499trl c1499trr
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1499t⟩
theorem c1499tll_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tll.values = true := by
  decide +kernel
theorem c1499tlr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tlr.values = true := by
  decide +kernel
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1499tll c1499tlr (by decide +kernel) c1499tll_closed c1499tlr_closed
theorem c1499trl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499trl.values = true := by
  decide +kernel
theorem c1499trr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499trr.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1499trl c1499trr (by decide +kernel) c1499trl_closed c1499trr_closed
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 11587188457
noncomputable def c1500tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03cc00f0c3c033000c303030c3330
noncomputable def c1500tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc333f0c0333c0ccfc0ff03030f0c
noncomputable def c1500tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c1500tlll c1500tllr
noncomputable def c1500tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0c733103c4fccf3303cccf33fcc
noncomputable def c1500tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403dc0f4ff1f3c43f1cfc7ff1
noncomputable def c1500tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1500tlrl c1500tlrr
noncomputable def c1500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1500tll c1500tlr
noncomputable def c1500trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c8cf2f3cb3fd03f70fd0ff40f2
noncomputable def c1500trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fc030c0f0033fcbff2000cc03
noncomputable def c1500trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1500trll c1500trlr
noncomputable def c1500trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03cfc3fc0c3c3cf0ffc3
noncomputable def c1500trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3ff0f0c3f30f3c3c3cf
noncomputable def c1500trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c1500trrl c1500trrr
noncomputable def c1500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c1500trl c1500trr
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1500t⟩
theorem c1500tlll_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tlll.values = true := by
  decide +kernel
theorem c1500tllr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tllr.values = true := by
  decide +kernel
theorem c1500tll_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c1500tlll c1500tllr (by decide +kernel) c1500tlll_closed c1500tllr_closed
theorem c1500tlrl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tlrl.values = true := by
  decide +kernel
theorem c1500tlrr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tlrr.values = true := by
  decide +kernel
theorem c1500tlr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1500tlrl c1500tlrr (by decide +kernel) c1500tlrl_closed c1500tlrr_closed
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1500tll c1500tlr (by decide +kernel) c1500tll_closed c1500tlr_closed
theorem c1500trll_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500trll.values = true := by
  decide +kernel
theorem c1500trlr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500trlr.values = true := by
  decide +kernel
theorem c1500trl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1500trll c1500trlr (by decide +kernel) c1500trll_closed c1500trlr_closed
theorem c1500trrl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500trrl.values = true := by
  decide +kernel
theorem c1500trrr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500trrr.values = true := by
  decide +kernel
theorem c1500trr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c1500trrl c1500trrr (by decide +kernel) c1500trrl_closed c1500trrr_closed
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c1500trl c1500trr (by decide +kernel) c1500trl_closed c1500trr_closed
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 11651188457
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f73f1c3c43f1c0f4fccc0c4c0c00c0c3033300f1
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f3c33c0c3c33f0cff20c0c3f2cff4cf2cfcb303
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 11779188457
noncomputable def c1502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00f3f2c3f43f23fc80f1c3c4c0c00c0c30c0c40fd
noncomputable def c1502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf003c0cfc33c3c3cf0c0c3cc0cf03c30cfc3
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1502t⟩
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  decide +kernel
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 11907188457
noncomputable def c1503tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c73ff00c0303c0ccf0c33f30000c33030030c333f0
noncomputable def c1503tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0cfc83ff203c0cccfd33cc400f1303f4cffd
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1503t⟩
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tl.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tr.values = true := by
  decide +kernel
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 11971188457
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf310c030c031030c433f0000c330300fcc03ff0
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf03fc80f0303f0c03f2303f40cfd03ff433f2
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 12035188457
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc303f3c0f030cfc83ff20030ccffd030c8ccfd003c4c0fd30ff40332
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 12099188457
noncomputable def c1506tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1506tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdccf40fdc3f73f1ccc40f1c3c703d
noncomputable def c1506tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1506tll c1506tlr
noncomputable def c1506trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c00cc030c0cff233c83f2cfc8003
noncomputable def c1506trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0c3f30f0f3c00f0f0f3c33f0f00f
noncomputable def c1506tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c1506trl c1506trr
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1506t⟩
theorem c1506tll_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tll.values = true := by
  decide +kernel
theorem c1506tlr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tlr.values = true := by
  decide +kernel
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1506tll c1506tlr (by decide +kernel) c1506tll_closed c1506tlr_closed
theorem c1506trl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506trl.values = true := by
  decide +kernel
theorem c1506trr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506trr.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c1506trl c1506trr (by decide +kernel) c1506trl_closed c1506trr_closed
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 12227188457
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10cf303fcc300c43ff0000c330300cfc0300c
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0ffc80f3303fcc33f230ff40ffd33ff40ff2
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 12355188457
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c33f20ffc80f33300c400f1000c330300c030c0fd
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 12419188457
noncomputable def c1509tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c70313330fccccc4ff03030f3000c0c3033c0f0c
noncomputable def c1509tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff200cf3f2f3c83f23fc83fdcff40fdc0f733dc3f4cf2
noncomputable def c1509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1509tll c1509tlr
noncomputable def c1509trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3003f3f3f3cc3f33fccf33fccc33330cfc33cccccf3
noncomputable def c1509trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3cf0ffc3c30f303fc0fcc3cccf
noncomputable def c1509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c1509trl c1509trr
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1509t⟩
theorem c1509tll_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tll.values = true := by
  decide +kernel
theorem c1509tlr_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tlr.values = true := by
  decide +kernel
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1509tll c1509tlr (by decide +kernel) c1509tll_closed c1509tlr_closed
theorem c1509trl_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509trl.values = true := by
  decide +kernel
theorem c1509trr_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509trr.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c1509trl c1509trr (by decide +kernel) c1509trl_closed c1509trr_closed
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 12547188457
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10f330c031003c4300c000c33030033c030cc
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c0f3300f3c3cf233cf4c0fd0c3c833f2
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 12611188457
noncomputable def c1511tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3033ccccf303fcc0fc3330cc000c330300c0333ccc
noncomputable def c1511tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfd300f4cf3d303f40ff1003c40cf130fc4cff1
noncomputable def c1511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1511tll c1511tlr
noncomputable def c1511trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f2cf3c803f20cfcb30f230ff4cffd0c3c83cf2
noncomputable def c1511trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3f3f33cffc80f330fccc0ff3
noncomputable def c1511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1511trl c1511trr
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1511t⟩
theorem c1511tll_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tll.values = true := by
  decide +kernel
theorem c1511tlr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tlr.values = true := by
  decide +kernel
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1511tll c1511tlr (by decide +kernel) c1511tll_closed c1511tlr_closed
theorem c1511trl_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511trl.values = true := by
  decide +kernel
theorem c1511trr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511trr.values = true := by
  decide +kernel
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1511trl c1511trr (by decide +kernel) c1511trl_closed c1511trr_closed
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 12675188457
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff303f3c0f330cfc80ff200fcc00f1303f4300c000c33030300c40cf2
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 12739188457
noncomputable def c1513tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1513tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f733d03f73f1ccc40f1c3c703d
noncomputable def c1513tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1513tll c1513tlr
noncomputable def c1513trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30ccf3333ccf3f2cff4cf20fc8ff2
noncomputable def c1513trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cff333cc3f3cfcc0cf
noncomputable def c1513tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1513trl c1513trr
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1513t⟩
theorem c1513tll_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tll.values = true := by
  decide +kernel
theorem c1513tlr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tlr.values = true := by
  decide +kernel
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1513tll c1513tlr (by decide +kernel) c1513tll_closed c1513tlr_closed
theorem c1513trl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513trl.values = true := by
  decide +kernel
theorem c1513trr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513trr.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1513trl c1513trr (by decide +kernel) c1513trl_closed c1513trr_closed
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 14083188457
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff003c4c0fd0cfc833cc000c330300c030c031
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 15375988457
noncomputable def c1515tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd0c0c400f10c0f4300c000c330303c0c0c031
noncomputable def c1515tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff000fc00ff00ffc03ce0cff433f2003380fce
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1515t⟩
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515tl.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515tr.values = true := by
  decide +kernel
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 15398388457
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffe03ffcc0fd0cff433f20cf30c031000c330300c03000f1
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 15401588457
noncomputable def c1517t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc33fd0cfc80ffe300c400f1000c330300c030c0fd
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1517t⟩
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517t.values = true := by
  decide +kernel
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 15404788457
noncomputable def c1518tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f032fc0f4c0fd0cff4c031000c330300c03000f1
noncomputable def c1518tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffcf0fffc3fc33fefc0f8f0fefc3f80ffe
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c1518t⟩
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tl.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tr.values = true := by
  decide +kernel
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 15407988457
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f433fdfc0f4c0fd3c3f4c031fc0c7f030000c330300c03000f1
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff03ffff03f3c3fff0ff3cffbf3fe3c3fbf0fe0cff80ffe
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 15414388457
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff10ff30c031003c4300c000c3303003fc033cc
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc3ff203ff83ffd30ff433fd33ff433f2
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 15417588457
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4c031003c433cc000c330300c0303fcc
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc3ff203ff83ffd30ff433fd33ff433f2
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 16649588457
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff303f433f20cf38c031000c330300c03000f1
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 16662388457
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c430cc300c4030c000c330300c0300f0c
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc33ce00ffc33f2300f4c0fd0c3c830ce
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 2) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 2) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 2) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 16671988457
noncomputable def c1524t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc33f20cf380f3f300c400f1000c330300c030c0fd
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1524t⟩
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524t.values = true := by
  decide +kernel
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 16678388457
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cbf0f2303f400f1f00f7c0fd300c4f0ccfc330300c000c33030fc033c031
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf3fffcffc3ffffcff833fe3cff8f0fe3cfcbf3f2fc3f833ff
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 16681588457
noncomputable def c1526t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcf0fd0cfc833fe300c400f1000c330300c030c0fd
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1526t⟩
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526t.values = true := by
  decide +kernel
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 16684788457
noncomputable def c1527t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3fc0fff0cffbf03e3c3f8f0fffc0c800f1303f4300c000c33030300c433f2
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c1527t⟩
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527t.values = true := by
  decide +kernel
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 16703988457
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff303f433f20cff8c031000c330300c03000f1
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 17987188457
noncomputable def c1529tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc03330cc0f30c0c00c303030c3c0c
noncomputable def c1529tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fdc3f7cf103c70f133c403d
noncomputable def c1529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1529tll c1529tlr
noncomputable def c1529trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0fc030f0cff2c3c83f2cfcbff2
noncomputable def c1529trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcffff0fc3f33fc3ff
noncomputable def c1529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c1529trl c1529trr
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1529t⟩
theorem c1529tll_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tll.values = true := by
  decide +kernel
theorem c1529tlr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tlr.values = true := by
  decide +kernel
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1529tll c1529tlr (by decide +kernel) c1529tll_closed c1529tlr_closed
theorem c1529trl_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529trl.values = true := by
  decide +kernel
theorem c1529trr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529trr.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c1529trl c1529trr (by decide +kernel) c1529trl_closed c1529trr_closed
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 18051188457
noncomputable def c1530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcb3fdc3f43fd0fc80f1c3c4c0c00c0c30c0c40fd
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffffc3f0ff3c3f00c3c33f0ccff
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1530t⟩
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tl.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 18179188457
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0033fc83f2cfcbff203f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0fcfc30f0f3c3ff0f0ff
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 18307188457
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc8f3f2003c4c0fdf03f7f00c300c4300c000c330303c033c031
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33fffc00ff03f3c3fcf3ff
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 18499188457
noncomputable def c1533tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c70313330fccccc4ff03030f3000c0c3033c0f0c
noncomputable def c1533tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff2000f3f2f3c83f23fc83fdcff40fdc0f733dc3f4cf2
noncomputable def c1533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1533tll c1533tlr
noncomputable def c1533trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc300ff3c3f30c3c33f0cf03fc0c303300fc03cc0ccc3
noncomputable def c1533trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffcf3ffcfc33f30ffc3fccfccff
noncomputable def c1533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c1533trl c1533trr
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1533t⟩
theorem c1533tll_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tll.values = true := by
  decide +kernel
theorem c1533tlr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tlr.values = true := by
  decide +kernel
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1533tll c1533tlr (by decide +kernel) c1533tll_closed c1533tlr_closed
theorem c1533trl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533trl.values = true := by
  decide +kernel
theorem c1533trr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533trr.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c1533trl c1533trr (by decide +kernel) c1533trl_closed c1533trr_closed
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 18755188457
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc0fff3c3fff033fc0fff0fffc0c800f1303f4300c000c33030300c433f2
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 18819188457
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2c3f43f2cfc80f1c3c4c0c00c0c30c0c40fd
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 18947188457
noncomputable def c1536tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c800f1f00f4c0fd3c333f0cc000c330300c030c031
noncomputable def c1536tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0cffcf3fffcffcf0ff0cfcbf033fc0fff0ff
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c1536t⟩
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tl.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tr.values = true := by
  decide +kernel
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 19139188457
noncomputable def c1537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2c3f43f2cfc80f1c3c4c0c00c0c30c0c40fd
noncomputable def c1537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1537t⟩
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tl.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tr.values = true := by
  decide +kernel
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 20483188457
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff0cfc83ff230ff40ff1303f4cffd300c433cc0ff300ff0000c330300c03000f1
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 21763188457
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc80fff33ff4c0fd30ff433f2003c43fcc300c4300c000c330300cf300ff1
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 23107188457
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fdc0c40f1c3c70cc0f30c0c00c0c3003333cc
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc3c3cf0cfc30fcb3f20ff40f2c3c8ff2
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 23171188457
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3c40fdc3f703100c0c3030300f1
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffcfc30ffc3c30fcb3f23fcb3c3
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 23299188457
noncomputable def c1542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c40fdc3f703100c0c3030300f1
noncomputable def c1542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcfc33fc83c3cf0c0ff
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1542t⟩
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tl.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tr.values = true := by
  decide +kernel
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 23427188457
noncomputable def c1543tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fc4c03d033c4c031003c4c3f1ccf303f0ccc3300f30000c330300c0333fcc
noncomputable def c1543tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00fff3ff203f0cc3ff03fc833f2ccfc830f230ff4cffdcc3c83ff2
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c1543t⟩
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tl.values = true := by
  decide +kernel
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tr.values = true := by
  decide +kernel
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 23491188457
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c0fff0cfc8c0fd03ff40ff203cc4300c300c433f0000c330300ffc000f1
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 23555188457
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc303ffc0ff203cc833f20330c00f1303f4300c000c33030300c40332
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 23619188457
noncomputable def c1546tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1546tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff703d03c70f1cfc733d
noncomputable def c1546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1546tll c1546tlr
noncomputable def c1546trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0f003300c303cfc8ff2c3c8cf20fc8003
noncomputable def c1546trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0cff33f0ffc03f0f0f3c33f0f03f
noncomputable def c1546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c1546trl c1546trr
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1546t⟩
theorem c1546tll_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tll.values = true := by
  decide +kernel
theorem c1546tlr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tlr.values = true := by
  decide +kernel
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1546tll c1546tlr (by decide +kernel) c1546tll_closed c1546tlr_closed
theorem c1546trl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546trl.values = true := by
  decide +kernel
theorem c1546trr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546trr.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c1546trl c1546trr (by decide +kernel) c1546trl_closed c1546trr_closed
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 23747188457
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff0ffc80ff30cfc8c3fd33ff40ff2003c43fcc300c4300c000c330300cf30c0fd
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 24067188457
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43fcc300c4300c000c3303003fc033cc
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc3ff203fcc33f2303f4c3fd33ff40ff2
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 24131188457
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffc3ff203fcc33f230ff4cffd03fc80ff1300c400f10cf300030cc0c0300c0ff30c0fd
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 24195188457
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc33f203fc80ff3300c400f1000c330300c030c0fd
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part144
