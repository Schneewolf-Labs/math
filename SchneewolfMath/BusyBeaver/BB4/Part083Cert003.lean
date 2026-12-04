import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c360M : Machine 4 := unpackMachine4 7807847487
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3303c0f203f8c0303f0031000300000f0c31
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 9027055487
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03c83c300c400003f000d
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 9027063487
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03c83c300c400003f000d
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 9027079487
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0030f0c00d00000fc00c40f2
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 9027095487
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03c83c300c400003f000d
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 9027103487
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03c83c300c400003f000d
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 9027119487
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0030f0c00d00000fc00c40f2
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 9027135487
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f20f0c0310000c0003f003d
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 9027151487
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3c0cf03c83c3303c03d30c803100000fc0cc4f32
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 9027175487
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c0f20f0cc0f00c433100000c003f003d
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 9027183487
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303c3f20f0cf0f0cf40f100f43fc00000fc00c40f2
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 9027191487
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03c83c300c400003f003d
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 10313447487
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00383c300c400003f00f2
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 10326247487
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00383c300c400003f00f2
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 10329447487
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00383c300c400003f00f2
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 10358247487
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c03e0f0cc0f00c433100000c003f00f2
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 10361447487
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303c33e0f0cf0f0fc80f103c83fc00000fc00c403e
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 11587047487
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c3003c0f200000fc00c4003
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 14147063487
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d00c70313034cfc0003c0003f3cfc
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc3f33cbcf20f0fc3f
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 14147079487
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c0c4c0df034cfcf3f00fc0003c00c3f0031
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fc3ffcffcfc3ff0c3c3f3cb003cf0cc3f
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 14147103487
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30340f20f0c0310003c0003f000d
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 14147119487
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f03c80030f0c0310037c000000c0003f0c0d
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 14147135487
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f20f0c0310003c0003f0c3d
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 14147175487
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f20f0c0310003c0003f0c3d
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 14147183487
noncomputable def c384tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1157e5b98b47c6796e62d115781598b47c6605662d271981598b4001196dea71f19800052800000000401157800050800100116a727198000528
noncomputable def c384tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x455f96e5b1515781596c57c660565b1671981596c5022a002b2f408aab2dcbd00000008a040002b2dba10000dcb6e8408ab72dcbd
noncomputable def c384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2687011362996) c384tll c384tlr
noncomputable def c384trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x45382000196dce0a338b72dccd00100565b5400465b96d5abe2acb7336338ab2dccd9c6796e5b16af8800accd8ce2002b336af8b72dccd
noncomputable def c384trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ce2dcb679eaf8ab2d9e78ce2acb679eaf8b72d9e7022adcb5f7eaf8800a9e70000db9d00c08a8002797022aacb5f7e338800a9e7
noncomputable def c384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 9073667) c384trl c384trr
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2137255548613) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x65b902b396ddb96ab2d001401140010000), (unpackWindows 8 3 5 0x22b38cdf19c671abe28abc0040000), c384t⟩
theorem c384tll_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tll.values = true := by
  decide +kernel
theorem c384tlr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tlr.values = true := by
  decide +kernel
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2687011362996) c384tll c384tlr (by decide +kernel) c384tll_closed c384tlr_closed
theorem c384trl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384trl.values = true := by
  decide +kernel
theorem c384trr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384trr.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 9073667) c384trl c384trr (by decide +kernel) c384trl_closed c384trr_closed
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2137255548613) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 15430247487
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f23c0c400f20c0c40031c00c73031c03f0c03c003f0003c00000c000c00f0c0fc
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0ff303f0cf0f03c330f0f33c3cc00f30ce0c00cc0ce0033b00ce0c33803c3
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 15436647487
noncomputable def c386tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30031c03f0c0fc000c7003c00000c000000f000fc
noncomputable def c386tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3b00f2303cb0032cc0c4f031000c800f2
noncomputable def c386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c386tll c386tlr
noncomputable def c386trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f30ce0c00cc0ce3003800cec033830ce
noncomputable def c386trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0ff33c30c0fcc3c33030c03c3c0f0c33c3
noncomputable def c386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196803) c386trl c386trr
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c386t⟩
theorem c386tll_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tll.values = true := by
  decide +kernel
theorem c386tlr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tlr.values = true := by
  decide +kernel
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c386tll c386tlr (by decide +kernel) c386tll_closed c386tlr_closed
theorem c386trl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386trl.values = true := by
  decide +kernel
theorem c386trr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386trr.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196803) c386trl c386trr (by decide +kernel) c386trl_closed c386trr_closed
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 15439847487
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f20033800f2cc0c4f031c03c80031c00c700fc0000000fc303f03031
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303fcc0ff003fccf0c003f300ff03c330f0f30ce3033830ce00f0c33c3
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 15455847487
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f10ffc43cf103cc430f10cfc40cfc000c40fc00000003c0003f0f031
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f00f0c303f00cfc0fce0ff3830ce003c80cf200f380f03
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 15462247487
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ff00c3c333f80f203fbcfe30c40fc00c4c3c0003000f0f3c31
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 15471847487
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfe0f0cc3ff0c40f200000fc00c4cfe
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 16758247487
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ff0f83c3f0fc031f0c8cfc00000fcf3f00f2
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 18038247487
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f031003cbf3fc000c4f03100ff033fc00003c000003f0f3fc
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fcf03ffc0fc30fffc00c03c33c3fbf0fe3c00c303f
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 20547047487
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0cc3f00c400003f00f2
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 21827063487
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f20f0c00d00000fc00c40cd
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 21827079487
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf343f1033403100000fc0ff00f1
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f0fc83c300fc0ff
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 21827095487
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03c83c330fc031000030003f00cd
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 21827103487
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03c83c330fc33100000fc00c40cd
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 21827119487
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc0f20c0c3c300c433100000c003f00cd
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 21827159487
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03c83c300c400003f00fd
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 21827175487
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30fc0f20f0cf3f03f40310cc40fc00003c00ff03fd
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 21827183487
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c303c83f230fc3f103f43fc00000fc00c43fd
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 21827191487
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fc83c330fc0fd0ff43fc00000fc00c40f2
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 21827199487
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03c83c300c400003f00fd
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 23126247487
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03383c330fc031000030003f00f2
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 23129447487
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03383c330fc33100000fc00c40f2
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 23158247487
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30fc3fe0f0cf3f03c80310cc40fc00003c00ff00fe
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 23161447487
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c303f83fe30fc3f103c83fc00000fc00c43f2
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 24387047487
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0cc3f00c400003f00f2
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 131055267
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c300c80f2030c00d000000c00c40cd
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 131055287
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c800300c400000300cd
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 131055427
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0cd03c80310000c0000f000d
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 134255447
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f20338c31000003c00c40cd
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 137455447
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303340f20338c31000003c00c400d
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 140655447
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303c800e033800d0334031000003c30c4032
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 150255447
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c43331000c43031030c40c3c00cf00f00000000300000f00f3c
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3803c3003380cce00f3800cd0333433f10c3c43cf10ffc400f2
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 153455447
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c4033103cc430f103cf0003100000003c00cf03031
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30033803ce03f3800f20ffc400cd033340cf2
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 156655447
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c43cf100cc400310c0c40f3100cf00fc0000f00cc00000000c000f000f3c
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c03c300f380cf2003380fce03cc80ccd00cc80f0d0ffc4030d0033400f2
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 159855447
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c030300f0c03f200f3400f200338300d0c0c400f1003f0000030000003c000c400cd
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 166255447
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe0f0c0fe03340f233f803130c4c3c000003cf0f3c31
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 169455447
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0cd03c80fe00c4c31000300000f0c0d
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 182255447
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc400310c0c4003c0000003c003f000f3c
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c00fe03ff800f20ffc400cd033340cf2
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 185455447
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc303f003fc30ff0c03c00000c000000f000fc
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff1ccfc40ff10ffc403f1000c43031cc0c433f1
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcd0cf3733cd03f3730cdcc03400cd0c33403cd
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0ccffe00f0cc0fe003c80ff2003f80ffe
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 188655447
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c0fc300fc803cd003c800fe0c03400310c0c4003c00000c000003f000cd
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 191855447
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f8c31000003c00c40cd
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 1411055467
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f20f0c0cd000003c00c4c32
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 2691055467
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80f20f0c00d000003c00c40cd
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 5251055467
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0030f0c00f0334c32000003c00c40f2
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 7811055467
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33343032000c40c31003340c3c00cf00f00000000300000f00f3c
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf00f0c00cf0333c3cf20cfc800f20ccc83f320c3c83ff2
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 2) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 9091055467
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c80f31003340ccd03cf0003100000003c00cf00331
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf00f0c00cf00f3c33f20c3c80cf20f3c83ff2
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 10371055467
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3400cd03cc4003100cc4030d00cf00fc0000f00cc00000000c000f000f3c
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf00f0c3ff20330c00cf0f3c830f2033c80f320c0c80332003c833f2
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 14211055467
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc3c3f0c80f203fc0310334c3c000003cf0f0c32
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 18051055467
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf230c80f233cb031000003c00c40cd
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0f0cc3ff0fccff
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 20611055467
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334003103cc4003c0000003c003f000f3c
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc03c3003fc33f20c0c800f2033c83ff2
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 24451055467
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f20f0c0cd000003c00c4c32
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 2691055487
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf2300c3c3c0c40cd000003c00c40f2
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 5251055487
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3c3000cc03003c0cd03c8031000003cc0c4cf2
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 7811055487
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x93d402df2c64f55f37cb100100116474004321591d00017642a840895d907d493d40000a0400416ec84800000000400089000279400119bb21200000002281
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x112796ec543449f9bb150d127800050b022402dd8fc0895f3763f449f9be6ea800008a74030000c854e091278005baa449e5be6ea800042a7403
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xcdf25be6f9b80b7642b764337616ec008a00140010000), (unpackWindows 4 3 5 0x224893c0040000), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 2) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 9091055487
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3334c0cd0333400cdc3cc4cf31c0334c031000c7003103cf00000000f3003cc3cf00f31
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303cf0cf0c03cfc0f0c300300f0cc3c3333c80cf2c33c8c0f2003cb00f20c3c83cf2
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 10371055487
noncomputable def c439tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03103cc70f3c000c70031000f3003c0000003c0c0f000f3c
noncomputable def c439tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33334c0cd033370ccd33c3400cd33cc40f0dc3c3700cd
noncomputable def c439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200497) c439tll c439tlr
noncomputable def c439trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c80cf2c33c8ccf2c03c8c0f2c3cc8cf32003c830f2
noncomputable def c439trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f3cc3c30cf0c03cf0f30c03c30330f0cc33330f03c3
noncomputable def c439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c439trl c439trr
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c439t⟩
theorem c439tll_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tll.values = true := by
  decide +kernel
theorem c439tlr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tlr.values = true := by
  decide +kernel
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200497) c439tll c439tlr (by decide +kernel) c439tll_closed c439tlr_closed
theorem c439trl_closed : every (GhostNGram.checkLocal c439M c439S 2) c439trl.values = true := by
  decide +kernel
theorem c439trr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439trr.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c439trl c439trr (by decide +kernel) c439trl_closed c439trr_closed
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 2) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 11651055487
noncomputable def c440tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc73310ff0031c0c403c0cf00c000003000f000fc
noncomputable def c440tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb0cd0f373cdc03730dc3c43f1cfc40cd
noncomputable def c440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c440tll c440tlr
noncomputable def c440trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc30f0c303cc0cf03000f0030fcb3f23fc8c03
noncomputable def c440trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3cf0f333c3cf303c30f3f0c00fc03f30f
noncomputable def c440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c440trl c440trr
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c440t⟩
theorem c440tll_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tll.values = true := by
  decide +kernel
theorem c440tlr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tlr.values = true := by
  decide +kernel
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c440tll c440tlr (by decide +kernel) c440tll_closed c440tlr_closed
theorem c440trl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440trl.values = true := by
  decide +kernel
theorem c440trr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440trr.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c440trl c440trr (by decide +kernel) c440trl_closed c440trr_closed
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 15491055487
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc334031000003cc0f3031
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffcfc30ffc3c3c3c8cf2300f3c3
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 18051055487
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c80f233cb031000003c00c40cd
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff00c3c3f0ffcff
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 20611055487
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x20f51b6074000074f51b2161128000014040000000085010002000856074000815d3d46000861d3d445b1129e00084d34000000000080002180000911444a7800133571129e00015774
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x861115d3ca5329e340000861ca7970000131700860015d3d1ca78d0000214f000002147200c000051b1c8030000000851c0800003d46c70221844000574a8861100000a0b
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 426928344882749) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x574f51b74f50574f002140005000080000), (unpackWindows 6 3 6 0x44a78021821845844a000200000), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 426928344882749) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 21891055487
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc0c43f103343fc000003c03f0031
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c333c83f2300cc3f
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 24451055487
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3703103343fc000003c03f0031
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f33c8c030f0c0ff
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 134271207
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x383c3033400000c40f2
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 143871207
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c30038003033400000c40f2
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 166271207
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f200f80c300340cd0000c0000c4032
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 7852671207
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc800f20c0c83c320ccc80c31003340f00000000300000c40ccd
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf00f0c00cf0333c0c3e00cf83ff20f3c833f2000f80f3e
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 20652671207
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c800cd0333400310000003c003f000f31
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc03c3003fc003e033c833f20ffc80f3e
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 7855871207
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x114e0800049d53820001793aa860d500b7cc983557cdf32400000022810010011607400466f27400000000040000416f274083540000a0400449d581d
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x110696f253b441b9bc94ed106800050b022002de4dc0885f3793702217939b5800008a7403441a0016ea910696f9baa441b9be6ea80003aa7403
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36507231894) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xcdf25be6f9b80b793ab9bc8b795e4e008a00140010000), (unpackWindows 4 3 5 0x22088340040000), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36507231894) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 1411079207
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c00f033400000c40f2
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 3971079207
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c003030c3c30334032000003100340f2
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 14211079207
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03c80030f0c00d0000c0000c40cd
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 15510279207
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c43f10cc4f3103c4031c0c730000003003c00c31
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f340f233343cdcf34f0d0334c0d003700d0c370cd
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0c0c3000f0030c0f0ce0f3b3f233c83f2033b3ce
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03f0f0f3c33f0c33f
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 15542279207
noncomputable def c456tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf10cc73313cc4031c0c73c000003c03f00c31
noncomputable def c456tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcdc334ccd0f3730d3c34c0d3fc400d0c340cd
noncomputable def c456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c456tll c456tlr
noncomputable def c456trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f303cff8003c00c0fec3f83f2c3c8cf2cfc83fe
noncomputable def c456trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc03fc0ff3c3c30c3c33f0c33f
noncomputable def c456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c456trl c456trr
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c456t⟩
theorem c456tll_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tll.values = true := by
  decide +kernel
theorem c456tlr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tlr.values = true := by
  decide +kernel
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c456tll c456tlr (by decide +kernel) c456tll_closed c456tlr_closed
theorem c456trl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456trl.values = true := by
  decide +kernel
theorem c456trr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456trr.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c456trl c456trr (by decide +kernel) c456trl_closed c456trr_closed
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 16806279207
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2c03cb00cd303343032c00c4300d00000f000000c400cd
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03fc003fc00fc00ffc0f0cc3c30c0f8c00300f0c33c3
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xccc00), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 134335227
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0fd03c80ce303003100030000030c31
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 137535227
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0f0c03d03f40f2303003100030003000c31
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 140735227
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c3003803203c80ce00f403130c4c00000300030300fd
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 150335227
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383c303f4c313cc40f23c330c030303000003000cc00031
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 153535227
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383c303f43313cc40f200c4c0c3c333000003000c300c31
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 156735227
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4cc03030f0ccc00f00000300030030c0
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303c80ce030c0fd3cc403d0cf4332
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 166335227
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f40f203f803100030003030c31
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 169535227
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cc3d03f40f230300310003000f000c31
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 182335227
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c43f0c000c4c3c000000c00000f00300c
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c00fe033f800f20fcc400fd033f40cf2
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 185535227
noncomputable def c467tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1179014dc5485e4053715310b800a934bcb0002a4d312c000a93485e400014a25890000528000000004011790000508022e000a452f0b800a934
noncomputable def c467tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f2c29b596cc4b0a6d65b008ba9b596cbc2ea6d65b310ba9b596c45e5baef1521796ebbc5445e4daef15217936bbc549624daef1525896ebbc54
noncomputable def c467tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2579397663828) c467tlll c467tllr
noncomputable def c467tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5775da145e00536ef400436bbb9d0011baeee7400029b5da1c4b15dd65b00000002281bc2f5dd65b310bd77596cbcb15dd65b00040045b9d
noncomputable def c467tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x310ba9b5dc1bcb0a6d77065886ebbbbd022ea6d7706f0ba9b5dc19620daeeef51786ebbbbd96200536ef517836bbbbd85e0daeeef61786ebbbbd
noncomputable def c467tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2299956353981) c467tlrl c467tlrr
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37538453868) c467tll c467tlr
noncomputable def c467trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x312c000a6c900000114e0af0b800a6c9c42e0029b26f2c000a6c9bcb15dd770712c5775dc1022f5dd7706f0bd775dc1c42f5dd770408b800a6c9
noncomputable def c467trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x46ebbade45e1baeeb7917836bbade85e0daeeb7a58836bbade85e00536b7a588014dade0001baece08004014dade45e00536b7800436bbade
noncomputable def c467trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57389954) c467trll c467trlr
noncomputable def c467trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25896ebb7e20000229d00e58936bb7e245e5baedf8a1796ebb7e296240535f8917936bb7e29621baeeb79179014d7e285e40535f8a17936bb7e2
noncomputable def c467trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc4b15dbe12ef0bd76f84bc42f5dbe12ef2c576f84bbcb0a6be12f12c29af84b022ea6be12ef0ba9af84bc42ea6be12c08bd76f84b
noncomputable def c467trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91649027) c467trrl c467trrr
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2300071099102) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3379109256641) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6ebb6d775dd54da814d001401140010000), (unpackWindows 13 3 5 0x6258bcb1885ef0b811796250bc91794b1085e08bc00040000), c467t⟩
theorem c467tlll_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlll.values = true := by
  decide +kernel
theorem c467tllr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tllr.values = true := by
  decide +kernel
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2579397663828) c467tlll c467tllr (by decide +kernel) c467tlll_closed c467tllr_closed
theorem c467tlrl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlrl.values = true := by
  decide +kernel
theorem c467tlrr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlrr.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2299956353981) c467tlrl c467tlrr (by decide +kernel) c467tlrl_closed c467tlrr_closed
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37538453868) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trll_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trll.values = true := by
  decide +kernel
theorem c467trlr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trlr.values = true := by
  decide +kernel
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57389954) c467trll c467trlr (by decide +kernel) c467trll_closed c467trlr_closed
theorem c467trrl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trrl.values = true := by
  decide +kernel
theorem c467trrr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trrr.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91649027) c467trrl c467trrr (by decide +kernel) c467trrl_closed c467trrr_closed
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2300071099102) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3379109256641) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 191935227
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f40f203f803100030003030c31
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 7811135247
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc4c031030c4cc310f0303f0c000000f000c0300031
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c3ff200f0c03cf003c830f233fc400fd033f43cf2
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 2) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 9091135247
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc40f3130fc4003100000300c0fc30c031
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c03c300f3c0cf2033f400f20c3c83ff2
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 10371135247
noncomputable def c471tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cc00000c003c00fc0
noncomputable def c471tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0f433dccf73f1c0c7331c3c403d
noncomputable def c471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c471tll c471tlr
noncomputable def c471trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff203cb0f233cb3320ff73fd0cc8f32
noncomputable def c471trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f3c3c30ccc30f0cfc3
noncomputable def c471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c471trl c471trr
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c471t⟩
theorem c471tll_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tll.values = true := by
  decide +kernel
theorem c471tlr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tlr.values = true := by
  decide +kernel
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c471tll c471tlr (by decide +kernel) c471tll_closed c471tlr_closed
theorem c471trl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471trl.values = true := by
  decide +kernel
theorem c471trr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471trr.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c471trl c471trr (by decide +kernel) c471trl_closed c471trr_closed
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 20611135247
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff1300c40f3130fc43f0c000000fc00c0300031
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc03c300ffc0cf2033f400f20c3c83ff2
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 21891135247
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x40045d9d0010fbf767408db5f787400000008a051b800006890236000a053f8a800052800000000403f898000100fe2a000142370f800dc3c
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1006befbc08d800d7c20000229d00c0005fa740346e006bff74000004538287f000026d61fc0002acd87f0002ab540003efd382
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56589985) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xfbf5afb81af001a01140010000), (unpackWindows 6 3 5 0x370f811b87f08dc00040000), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 2) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56589985) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 23171135247
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fd00f703d03f4fcc00c4c0c0000c003333031
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc3c3cf0cfc30fcb3f203cb0f233c8ff2
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 131135267
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc032003c830c3000c4c03d0000330000c03000fd
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 131135287
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c3ccf0cc003003c8c0f200f0f0031003f7300c00000300c000c4c0fd
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 150335447
noncomputable def c477tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cff00c3cf0f3f000003c000c03cc0
noncomputable def c477tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc4031f0c4ffcfcf0cfcf3f3ffc
noncomputable def c477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c477tll c477tlr
noncomputable def c477trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3cf7f3d03f4c3df3c4ff1ffc7c3d
noncomputable def c477trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfceff3bccefff40f233383ce
noncomputable def c477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c477trl c477trr
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c477t⟩
theorem c477tll_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tll.values = true := by
  decide +kernel
theorem c477tlr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tlr.values = true := by
  decide +kernel
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c477tll c477tlr (by decide +kernel) c477tll_closed c477tlr_closed
theorem c477trl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trl.values = true := by
  decide +kernel
theorem c477trr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trr.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c477trl c477trr (by decide +kernel) c477trl_closed c477trr_closed
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 153535447
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0fd03c8cce00c7c310000cc030f033d
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 156735447
noncomputable def c479tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cc03f03fc03c03f000000c00f000cc0
noncomputable def c479tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100f7c31fcc7cf13ff3ffcfcf0cfcf3f0031
noncomputable def c479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c479tll c479tlr
noncomputable def c479trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf200383fdfff4032fcf40fdf0f433d3cf7cfd
noncomputable def c479trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfceff380c3fc38ccef03830e3c3bcce
noncomputable def c479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c479trl c479trr
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c479t⟩
theorem c479tll_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tll.values = true := by
  decide +kernel
theorem c479tlr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tlr.values = true := by
  decide +kernel
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c479tll c479tlr (by decide +kernel) c479tll_closed c479tlr_closed
theorem c479trl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479trl.values = true := by
  decide +kernel
theorem c479trr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479trr.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c479trl c479trr (by decide +kernel) c479trl_closed c479trr_closed
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 182335447
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333fbcfef3f40fd33f40f200c4ffcfff3c3c0000c3c0ff3c31
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 185535447
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4031f0c4cfc0003c0030f3cfc
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfef3fbffd03f43fd3ff40f2
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 188735447
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff0031f0c4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0f0fcfe0ff8ffe03c83f2f3f43fdfff4cfe
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 1411135467
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3032cc0cb00fdc00c400fd303f4303ccc0f3003c00000003c300f00031
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cfcc33f00cfccf0c00cf3033f03c330f0cc0f2003cb00f200f0c33c3
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 2) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 2691135467
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f40310000c0030f3031
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf3f0cccf0f3c3c303cb0f233cb3c3
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 5251135467
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbc3203cb0f2c0c40fd0000c3c00c70fd
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033cccf0f3c00f0f0f3c33f0f00f
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 7811135467
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0323f0c800fd000c40c31033f4033c03cf0303c000000f000f0f03f3c
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c3ccf00f0c30cf00f3cf3f20ffc83cf2003c830f20cfc8fff2
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 9091135467
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc3203c83c300c433d0000cc030f00fd
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 11651135467
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf032003c80f31003f40cfd0fcf0003100000303c0ccf00331
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c030f03c3c30cf3ffc80c03033c8fcf23cfc803c3
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 14211135467
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0f20f0ccff00c40fd0000c3cf0f3c32
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 15491135467
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0c80f20f0cc3df0f4c3c0003c0000c40fd
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 18051135467
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbc3203cb0310000c3c00c40fd
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff00c3c3f0ffcff
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 7811135487
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f40031f00c40f3c00000303ccc0f0cf3c
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3f33c30cf3c03c3003c8f0f23c00c33c3
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 9091135487
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c33cf003c8f0f23c00fc03103cf4303c0000033c0000c400fd
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 2) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 15491135487
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffc0333cbcf20f0fcfd03f4cfd00c400030f3c3cc0c40f2
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 20611135487
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c30cffc00f23c3c8f003000c7c03100000303c03ff000fd
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 2) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 21891135487
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f43f100c703103f7cfc3ff3c3c0000c3c33f3ffc
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0f0fc3f0fffcf20fc80f23ff7ffd33cbc03
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 134343247
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf0c03c30cf0c30ce003c8c0f2cc33800fd0c0f7303dc00c400003003000313c0c4c0fd
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 134343267
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x32c03f4c0fdcc0f7003d0c0f400fd3c0c700310c0c4c00c00000000c000c4003d
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c330f0c33c300f0f00c33030f03c3cc33b00ce0c338c0f2003cb00f20033800c3
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 134343287
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f7303d003f700fdc00c4f03100000c00c000c4303d
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0f03c330f0c33c3cc33b0003c03c8c0f20c33803c3
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 134343327
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33383c303c8c3d03f40cef0c403130c400c0000c00c03003d
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 134343347
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33383c303f40f20338c31f0c700c000000c00c4c3d
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 134343527
noncomputable def c502tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff0303cccf03c00000cc0f300fc0
noncomputable def c502tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1fcc4cf1f3c7c310ff33fc00c4331
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c502tll c502tlr
noncomputable def c502trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f4f3d30f7c3d0cf7f3d
noncomputable def c502trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfceff3bccefff40f233383ce
noncomputable def c502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c502trl c502trr
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c502t⟩
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tll.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tlr.values = true := by
  decide +kernel
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502trl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502trl.values = true := by
  decide +kernel
theorem c502trr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502trr.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c502trl c502trr (by decide +kernel) c502trl_closed c502trr_closed
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 134343547
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4c3d0fc4cf1f3c4ff100c43fccff00fc000303cc3f3c31
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383c30f38ccef338fce03c8ffdfff7cfd03f4cfd0ff43f2
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 7823943207
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f33380f203383c330f7c3100f40310000c0030c40fd
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 14223943207
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303f400fdc03f4303dc00f4c03dcc0f4f0310c0c73031000c400000c0033000c00c4003d
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f000ff003f0cf0f03c330f0f33c3cc338c0ce0c33800cec03c8c0f2c033803c3
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 20623943207
noncomputable def c506tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331ff00031f0c43c00000cc0f300fc0
noncomputable def c506tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3df0f433d3cf7ff133c7cf13fc4c3d
noncomputable def c506tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c506tll c506tlr
noncomputable def c506trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce03c8ccef338ffd33f7cfd0ff7ffd
noncomputable def c506trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33fff383c3c0fc0ff
noncomputable def c506tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c506trl c506trr
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c506t⟩
theorem c506tll_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tll.values = true := by
  decide +kernel
theorem c506tlr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tlr.values = true := by
  decide +kernel
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c506tll c506tlr (by decide +kernel) c506tll_closed c506tlr_closed
theorem c506trl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506trl.values = true := by
  decide +kernel
theorem c506trr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506trr.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c506trl c506trr (by decide +kernel) c506trl_closed c506trr_closed
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 150343227
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc7f31f3c433100c7c313cc4f0ccf0030cc3000000c000c00f03f0c
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfceff38cce03c80cef338ffdf3f43fd03f7c3d3cf7f3d33f7ffd
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 150343267
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f40f2333bc31000030c00c4c3d
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
