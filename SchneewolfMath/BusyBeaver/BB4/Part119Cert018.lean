import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c1403M : Machine 4 := unpackMachine4 23084233457
noncomputable def c1403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c80f23037c0d30cbcfc03040fc00c03f033f03c1
noncomputable def c1403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcffefff803f33fbcfe30fbc3e03f83fe
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1403t⟩
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  decide +kernel
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 172273457
noncomputable def c1404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c0040c1c3070fc33f30f000c00f003f3cfc
noncomputable def c1404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fef00c03e30f80fe00c8c32ff04c3df0f7c32
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1404t⟩
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  decide +kernel
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 7724313457
noncomputable def c1405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d3cf43fc00c033003f00c1
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c33e033cff230c8f3233c803e
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1405t⟩
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tl.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 9004313457
noncomputable def c1406tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4fad201226a09f6f1089ace7dbc40000000c8040002b3d6b8000000006000020007ba4000009f5ae089a8007bc4
noncomputable def c1406tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x135bce739f5011339ab35535b80139f54d6e09ce7d535b800099d000009a9c440002b3a711012e0002674044826acd5
noncomputable def c1406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108712449) c1406tll c1406tlr
noncomputable def c1406trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x89a80008ce4d6339cfaa8002027d4b60008acf52d93588013eaa4d620000e08002000048e001c004faa93588273eaa
noncomputable def c1406trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x89ace7355f0008004d57c89a801355f226a09cd57c044cd59af6226b39aa3980074d59eea0112004ebd80024d59d27
noncomputable def c1406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591231625446) c1406trl c1406trr
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387829634) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2b3d04fb35667398273002739a81350000), (unpackWindows 4 3 5 0x226a02240020000), c1406t⟩
theorem c1406tll_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tll.values = true := by
  decide +kernel
theorem c1406tlr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tlr.values = true := by
  decide +kernel
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108712449) c1406tll c1406tlr (by decide +kernel) c1406tll_closed c1406tlr_closed
theorem c1406trl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406trl.values = true := by
  decide +kernel
theorem c1406trr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406trr.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591231625446) c1406trl c1406trr (by decide +kernel) c1406trl_closed c1406trr_closed
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387829634) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 10284313457
noncomputable def c1407tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c130f4ffcfff00c133f3cfc00c00f003f03fc
noncomputable def c1407tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c32f0c8332f3f4ffd3cf7f3d33f7ffd
noncomputable def c1407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1407tll c1407tlr
noncomputable def c1407trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e03fbc3e0cf8f3effc803e33cbcf23fc8c3e
noncomputable def c1407trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcffff80cff3f83fe3ff8ccf
noncomputable def c1407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1407trl c1407trr
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1407t⟩
theorem c1407tll_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tll.values = true := by
  decide +kernel
theorem c1407tlr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tlr.values = true := by
  decide +kernel
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1407tll c1407tlr (by decide +kernel) c1407tll_closed c1407tlr_closed
theorem c1407trl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407trl.values = true := by
  decide +kernel
theorem c1407trr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407trr.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1407trl c1407trr (by decide +kernel) c1407trl_closed c1407trr_closed
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 14124313457
noncomputable def c1408tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f000fc3c3f0303c000c0f0f0fc3c3f03c
noncomputable def c1408tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f4303dfc0f7f0013cff3f3fc3c00400c1
noncomputable def c1408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c1408tll c1408tlr
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffff3ff0cffcf3ff03ffcf0ff000f800fff00c833fd3cff7f3fd0c0cbf0ff
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1408t⟩
theorem c1408tll_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tll.values = true := by
  decide +kernel
theorem c1408tlr_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tlr.values = true := by
  decide +kernel
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c1408tll c1408tlr (by decide +kernel) c1408tll_closed c1408tlr_closed
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 20524313457
noncomputable def c1409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff7cfd3ff7c3d0f04c3d33f7ffc0ff0ffc33f00300fc00fcf3f00c1
noncomputable def c1409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffff80fff3fc3fe33fbcfef0fbc3200f8c3e03f8ffe
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1409t⟩
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  decide +kernel
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 23084313457
noncomputable def c1410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83f230f7c3d30cbcfc03040fc00c03f033f03c1
noncomputable def c1410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff80ff33fbcfe30fbc3e03f83fe
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1410t⟩
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tl.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tr.values = true := by
  decide +kernel
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 2604161497
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f07cfcc0040c103f30fc00c00f0c3c0cfc
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e03fb0fe30cbc323f07fc100c803e
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 3884169497
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc0c8c3200f80c100c0cf003f03cd
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 3884249497
noncomputable def c1413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f00f8c0fc0c8ffdfff4c320304cfcf3f3cf000c0cf003f03fd
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1413t⟩
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  decide +kernel
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 5292161497
noncomputable def c1414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c100040c1c3070fc33f30f000c00f003f3cfc
noncomputable def c1414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c0fec3fb003f0c803eff0403230c8c3e
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1414t⟩
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tl.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tr.values = true := by
  decide +kernel
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 5356161497
noncomputable def c1415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf07cfc03070c103f30fc00c00f0c3c0cfc
noncomputable def c1415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c0fec3fb003f0c803eff0403230c8c3e
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1415t⟩
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tl.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tr.values = true := by
  decide +kernel
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 5676161497
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00fb003030403003f0c32
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 7852161497
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c1f3f30fc33f3001f0f303c30f30f000c00f000f00fc
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f300c0fec3fbc0300f8c32f0cbfc1cf04fc100c8c3e
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 8940161497
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc80c130c8f320cf00fc00c033000f03fc
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cf0f033cccf33ccff30cf8c333cccc0f
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 11692161497
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80c10f04cfc00c00f003f0001
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c0fef0c803e30f8003
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 11756161497
noncomputable def c1420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c0fe00f8c3e000cc320f0403233f003003c00fc0307c32
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1420t⟩
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  decide +kernel
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 12012161497
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80c10f04cfc00c00f003f0001
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c0fef0c803e30f8003
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 12076161497
noncomputable def c1422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c0fe00f8c3e000cc320f0403233f003003c00fc0307c32
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1422t⟩
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  decide +kernel
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 12588161497
noncomputable def c1423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f03f803e30f803330c80c10f040fc00c00f033f3c32
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1423t⟩
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  decide +kernel
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 12716161497
noncomputable def c1424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf200f83c130cbc3233f3cfc00c03f003f00c1
noncomputable def c1424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fffe00cc00ff3f83fef0f80fe33f8ffe
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1424t⟩
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tl.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tr.values = true := by
  decide +kernel
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 14124177497
noncomputable def c1425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf040c1f3f0001c3040fcc3f00f000c3c30c3c0cfc
noncomputable def c1425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc0fe00f8c3ec3f803230c8ccdff0700df337c32
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1425t⟩
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tl.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tr.values = true := by
  decide +kernel
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 14124257497
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c010307cf000c3c3033c00fc
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3200fbffdf3f43fd3ff7032
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 14124297497
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff7cfc03040fc00c3c3033f03c1
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f0ff8ffefff80fe33f8c3ef0c803ef0fbcfe
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 14124305497
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320304cfdf3f4cfc00c3c3003f3cfc
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ffbffe30ffcfe00fbc3e33f83fe
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 14124313497
noncomputable def c1429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30fcc3200fbc3f33f7cfc03040fc00c3c3033f3cfd
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1429t⟩
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  decide +kernel
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 15404169497
noncomputable def c1430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc3200fbfcdcf34fcdc0cb0c1f0040c103f003033c3cf0c3f03cd
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1430t⟩
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  decide +kernel
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 15404233497
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf3433cdccf34f3c10cf0733c1fcf07f001cc3f0f001003f000303c3c3f0f00c3f000c1
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcff3f3f3fcffcf3f03cfccf3f0fcfc303f303fbc0fe000fbc0320c0c8f032cc0f8f03f
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 15404249497
noncomputable def c1432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03e30ff0323ff7ffd30c80c1f3f3c0103f003033c3cf033f03fd
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1432t⟩
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  decide +kernel
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 15404313497
noncomputable def c1433t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f03fffc0320c0c8003e3c00400c1000c0f0f0003f033fd
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1433t⟩
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433t.values = true := by
  decide +kernel
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 18092161497
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c0040c1c3070fc33f30f000c00f003f3cfc
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc0fec3fbc03f0c803eff0403230c8c3e
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 21804209497
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80cd0f343fc00c033003f00c1
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fc33e33c8ff200f8c3f
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 24748161497
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8f3233c83fc00c033003f00c1
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcf3f0cf83c330fc0ff
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 24812161497
noncomputable def c1437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3e00f8c3e03c8c32f0c83f20307cfc0c040fc00c03f033f03c1
noncomputable def c1437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffffe0f0c3fe33fbcfe3ffbc3f
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1437t⟩
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  decide +kernel
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 24876161497
noncomputable def c1438tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ffcfff00c133f3cfc00c00f003f03fc
noncomputable def c1438tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ff2ffc803efcc8cf2f0c83323ccbcf2
noncomputable def c1438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1438tll c1438tlr
noncomputable def c1438trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c1438trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c1438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1438trl c1438trr
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1438t⟩
theorem c1438tll_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tll.values = true := by
  decide +kernel
theorem c1438tlr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tlr.values = true := by
  decide +kernel
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1438tll c1438tlr (by decide +kernel) c1438tll_closed c1438tlr_closed
theorem c1438trl_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438trl.values = true := by
  decide +kernel
theorem c1438trr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438trr.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1438trl c1438trr (by decide +kernel) c1438trl_closed c1438trr_closed
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 25068161497
noncomputable def c1439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f330c803e3ff003003f0cfc0304c3f
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1439t⟩
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  decide +kernel
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 25388161497
noncomputable def c1440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e03f803e30cbc3230fbcfc03040fc00c03f033f03c1
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3f330fcffef3f83fefffbc3f
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1440t⟩
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tl.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 25452161497
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe33f8c3ef0c803ef0f80c10f04cfc00c00fcf3f0c32
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffffe0ff8ffe0fcc0ff
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 25516161497
noncomputable def c1442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f80fe00fbc320fc8c3e0f07cfc03040fc00c03f033f0c32
noncomputable def c1442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3f330fcffef3f83fefffbc3f
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1442t⟩
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tl.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tr.values = true := by
  decide +kernel
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 44161537
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ffcfff00c133f3cfc00c03f003f03fc
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffef0f80fef0c803e30f8cfe
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 172233557
noncomputable def c1444t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f80f033c0c8003e0c0f803c100f3430fc000c000fc003043032
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1444t⟩
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444t.values = true := by
  decide +kernel
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 428233557
noncomputable def c1445tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30323c0c803cd0030403c103f340cfc0f3f000fc000c00c300c3f03ffc
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfe03c0c3f3e030f83c3e003f8fff2000f8ff323f0c83f323cfc8303e
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1445t⟩
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tl.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 492233557
noncomputable def c1446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3400c100f0403cd0c3f03ffc000c00cf0003f00c01
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c3f3e003f80cfe3ffc8003e3c0c80f323cfc8303e
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1446t⟩
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tl.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 556233557
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c80c3203f3403c100f3430320fff00cfc0f3f000fc000c000f00c3f000c1
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfe03c0c3f3e030f83c3e003f8fff2000f8ff323f0c83f323cfc8303e
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 620233557
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c8fc320c0c803cd03f34f032003043cfc0fff030fc000c000fc033f003c1
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0303c0c0cfe0fcf800fe0000c303e030f8fff23fcc8f3f2000f83c3e
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 2) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 2) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 2) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 748233557
noncomputable def c1449t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf330c0f800fe3c0c80fcd0c0c8003e00f0430fc003043ff0000c033f0003f003cd
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1449t⟩
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449t.values = true := by
  decide +kernel
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 812233557
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f37c3cd3cf07f3c100f3400c100f0430fc000c000fccc3f033c1
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccfff3303ccc3f33cfccc00fe303f8303e3c0c8003ecc0fbc0fe
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 1068233557
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd0030403c100f3430fc000c00cf0003f03ffc
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf330fcf800fe033f8003e3c0c8f3f23ffc8303e
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 1260233557
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c803cd03f3430320fff000c1000c000fc0c3f003c1
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc0f33033cc03f30fcf800fe3ffc8003e0c0f80cfe
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 172313557
noncomputable def c1453t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f80fc33c0c8003e0c0f803c100ff430fc000c000fc003043032
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1453t⟩
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453t.values = true := by
  decide +kernel
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 556313557
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c803c100ff40ffd0c3f03ffc000c00cf0003f000c1
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30fcf800fe033f8003e03cc8f3f23ffc8303e
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 620313557
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c8fc320c0c803fd03ff4f032003043cfc0fff030fc000c000fc033f003c1
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0fc30000c00fe033f80c030f0f8303e030f8fff23fcc8f3f2000f83f3e
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 748313557
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff30c0f800fe3c0c80ffd0c0c8003e00f043ffc0030430fc000c000fc0cff003fd
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 1260313557
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f80ff33c0c8003e0c0f803c100ff430fc000c000fc003043032
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 44161577
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203043c130c8cfc00c03f003f3cfc
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffef3f83fe3ff80fe00f8c3ef0f8cfe
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 172169597
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3200f80c3030400d00c003c03f00cd
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 172185597
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c803e030403003f00cd
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 172209597
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83c33fc8f3233c803e0f340c103340fc00c03300ff0c32
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 172233597
noncomputable def c1462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c03e0c0c0cd00c00fc0304c32
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1462t⟩
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  decide +kernel
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 172257597
noncomputable def c1463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0304c3df0f40fc00c0cf0f3c3c01
noncomputable def c1463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3200fbffdf3f43fd3ff7032
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1463t⟩
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tl.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tr.values = true := by
  decide +kernel
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 5356161597
noncomputable def c1464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c83c100c8cfc00c00f003f00c1
noncomputable def c1464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c00300f8c3e03f83c3
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1464t⟩
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tl.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tr.values = true := by
  decide +kernel
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 7916161597
noncomputable def c1465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c00c03300cf00fc
noncomputable def c1465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fc8f320304c32f0cbf32
noncomputable def c1465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1465tll c1465tlr
noncomputable def c1465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03f8cfef3f8f3e30fbc3e0cfbf3e
noncomputable def c1465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cffff80c30f0cccf
noncomputable def c1465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1465trl c1465trr
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1465t⟩
theorem c1465tll_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tll.values = true := by
  decide +kernel
theorem c1465tlr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tlr.values = true := by
  decide +kernel
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1465tll c1465tlr (by decide +kernel) c1465tll_closed c1465tlr_closed
theorem c1465trl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465trl.values = true := by
  decide +kernel
theorem c1465trr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465trr.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1465trl c1465trr (by decide +kernel) c1465trl_closed c1465trr_closed
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 10476161597
noncomputable def c1466tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c00f003f3cfc
noncomputable def c1466tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233c83320f04c32f0c8f32
noncomputable def c1466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1466tll c1466tlr
noncomputable def c1466trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1466trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3fffef3f83fe3ff83c3
noncomputable def c1466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1466trl c1466trr
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1466t⟩
theorem c1466tll_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tll.values = true := by
  decide +kernel
theorem c1466tlr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tlr.values = true := by
  decide +kernel
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1466tll c1466tlr (by decide +kernel) c1466tll_closed c1466tlr_closed
theorem c1466trl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466trl.values = true := by
  decide +kernel
theorem c1466trr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466trr.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1466trl c1466trr (by decide +kernel) c1466trl_closed c1466trr_closed
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 11756161597
noncomputable def c1467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffc03f0cfc00c00f00fc3cfc
noncomputable def c1467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffc8cf2f3c83f23ccbf3230cbc320cc80f2
noncomputable def c1467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1467tll c1467tlr
noncomputable def c1467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefff8cfef3f83fe3cfbf3e30fbc3e0cf80fe
noncomputable def c1467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cf0ffc3c3cf303fc0f0c0c3c3003c30f
noncomputable def c1467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1467trl c1467trr
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1467t⟩
theorem c1467tll_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tll.values = true := by
  decide +kernel
theorem c1467tlr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tlr.values = true := by
  decide +kernel
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1467tll c1467tlr (by decide +kernel) c1467tll_closed c1467tlr_closed
theorem c1467trl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467trl.values = true := by
  decide +kernel
theorem c1467trr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467trr.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1467trl c1467trr (by decide +kernel) c1467trl_closed c1467trr_closed
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 20716161597
noncomputable def c1468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32fff00c10f07cfc0ff00fc00c03f033f0ffc
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83c30fffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1468t⟩
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tl.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 23276161597
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f200f83c130cbc3233f3cfc00c03f003f00c1
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0f0c3fff3f83fef0f80fe33f8ffe
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 4140161597
noncomputable def c1470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f83c3030403003f0c32
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1470t⟩
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  decide +kernel
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 7980161597
noncomputable def c1471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0cf8ff200f83c33cc80c130c80fc00c03300ff0cf2
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1471t⟩
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  decide +kernel
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 10540161597
noncomputable def c1472tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c00f003f3cfc
noncomputable def c1472tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf2f3c8f3230cbc320ccbf32
noncomputable def c1472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1472tll c1472tlr
noncomputable def c1472trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbf3e03f833e00f8c3ef0f8f3e
noncomputable def c1472trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3c3c30ff8ffefff80cf
noncomputable def c1472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1472trl c1472trr
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1472t⟩
theorem c1472tll_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tll.values = true := by
  decide +kernel
theorem c1472tlr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tlr.values = true := by
  decide +kernel
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1472tll c1472tlr (by decide +kernel) c1472tll_closed c1472tlr_closed
theorem c1472trl_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472trl.values = true := by
  decide +kernel
theorem c1472trr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472trr.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1472trl c1472trr (by decide +kernel) c1472trl_closed c1472trr_closed
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 14380161597
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03e0f0c0c100c0c3c03f0c32
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 20780161597
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3200f83c1fff00c130cbcfc0ff00fc00c03f033f0ffc
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff0f0c0ff0ffc3fe3ff8cfef0f80fef3fbffe
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 23340161597
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3e30cbc320fcbcfc03040fc00c03f033f03c1
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3c303fc3ff0ff8ffe03f8cfef3fbffe
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 428161597
noncomputable def c1476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf83c333c8ff200f80c130c80fc00c03300ff0f32
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1476t⟩
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  decide +kernel
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 4332161597
noncomputable def c1477tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x80001239315800089e8ae20000e080001e6e20101120000e0a8b880003820000000c80634580079c4a516001e71000200079a4000000006000001e776904c56001e7100004eed201
noncomputable def c1477tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x234a00f3a2fa52803ce8bc89880f3a2f011203ce37800000f37134c6803ce8bd31a00075ce8d28001d73800200f3bbaa51600022780021e774b62262001d73a94a00075ce
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2423837952158) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3cee03cc0038000), (unpackWindows 10 3 5 0x294a46944c6844c6945c68b4c5602240020000), c1477t⟩
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tl.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tr.values = true := by
  decide +kernel
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2423837952158) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 5612161597
noncomputable def c1478tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x67b1201ae9c00763e3da7001d8f80000000c8075e58007cd4000000006000001f3d8900008001f2b17568007cd4
noncomputable def c1478tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8000163bcba8000382ab6a0000e0bda70008f595d740ec7ce75ed03b1f39ae9c0023d640458000382
noncomputable def c1478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32711169) c1478tll c1478tlr
noncomputable def c1478trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11603e6bd88ba80076e6d7960002bd80021f3d5c6d3bc0003a8abaf001d5c6f6bc007571800200f9eca
noncomputable def c1478trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd7b4001dd9c8ba80f9d375d74001dd9ebaf00f9d2f000003e644eba70000b1ff69c0002c7fdaf00f9d2f
noncomputable def c1478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3636495123459) c1478trl c1478trr
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603767634590) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1f3d003a03e40038000), (unpackWindows 12 3 5 0xf6bd5d7b5ed2eba22ebed3aba72eadd796022c0020000), c1478t⟩
theorem c1478tll_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tll.values = true := by
  decide +kernel
theorem c1478tlr_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tlr.values = true := by
  decide +kernel
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32711169) c1478tll c1478tlr (by decide +kernel) c1478tll_closed c1478tlr_closed
theorem c1478trl_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478trl.values = true := by
  decide +kernel
theorem c1478trr_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478trr.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3636495123459) c1478trl c1478trr (by decide +kernel) c1478trl_closed c1478trr_closed
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603767634590) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 8172161597
noncomputable def c1479tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0cf0f3c00c03300fc3f3c
noncomputable def c1479tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbf3203c8cf230cbc320c040c10f04f32
noncomputable def c1479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1479tll c1479tlr
noncomputable def c1479trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f8f3efcf80fe30fbc3e3fcbff200f833e
noncomputable def c1479trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf0f0c0cf3ffbffe030cccf
noncomputable def c1479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1479trl c1479trr
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1479t⟩
theorem c1479tll_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tll.values = true := by
  decide +kernel
theorem c1479tlr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tlr.values = true := by
  decide +kernel
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1479tll c1479tlr (by decide +kernel) c1479tll_closed c1479tlr_closed
theorem c1479trl_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479trl.values = true := by
  decide +kernel
theorem c1479trr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479trr.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1479trl c1479trr (by decide +kernel) c1479trl_closed c1479trr_closed
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 10732161597
noncomputable def c1480tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff00fc00c00f00fc0cfc
noncomputable def c1480tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23ccbf3203cbc3203043c130c8332
noncomputable def c1480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1480tll c1480tlr
noncomputable def c1480trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf803e0fc8ff2ffc8c3e
noncomputable def c1480trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f0c3cf3f3cffe33fbcfe0ffbffe
noncomputable def c1480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1480trl c1480trr
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1480t⟩
theorem c1480tll_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tll.values = true := by
  decide +kernel
theorem c1480tlr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tlr.values = true := by
  decide +kernel
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1480tll c1480tlr (by decide +kernel) c1480tll_closed c1480tlr_closed
theorem c1480trl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480trl.values = true := by
  decide +kernel
theorem c1480trr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480trr.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1480trl c1480trr (by decide +kernel) c1480trl_closed c1480trr_closed
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 12012161597
noncomputable def c1481tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc040c13ff3ffc0004cfcf3f03f000c00f003f03fc
noncomputable def c1481tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc80f233cbcf20cc8f3200c8c32f0cbf32
noncomputable def c1481tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1481tll c1481tlr
noncomputable def c1481trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffe33fbcfe0ff8f3efcfbc3e00f8c3e0cf80fe
noncomputable def c1481trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cf0ffc3c3cf303fc0f0c0c3c3003c30f
noncomputable def c1481tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1481trl c1481trr
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1481t⟩
theorem c1481tll_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tll.values = true := by
  decide +kernel
theorem c1481tlr_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tlr.values = true := by
  decide +kernel
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1481tll c1481tlr (by decide +kernel) c1481tll_closed c1481tlr_closed
theorem c1481trl_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481trl.values = true := by
  decide +kernel
theorem c1481trr_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481trr.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1481trl c1481trr (by decide +kernel) c1481trl_closed c1481trr_closed
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 14572161597
noncomputable def c1482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3203c83c10c040c130cbcfc3ff00fc00c03f033f3ffc
noncomputable def c1482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3c33ffbffe0ffccfef3fbc3e00f8c3e03f83fe
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1482t⟩
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tl.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tr.values = true := by
  decide +kernel
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 17132161597
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f20f04c32f0cbcfc0c040fc00c03f033f00c1
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83c30fffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 20972161597
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c80f20f043010304c323ff3cfc0ff00fc00c03f033f3ffc
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3c33ffbffe0ffccfef3fbc3e00f8c3e03f83fe
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 23532161597
noncomputable def c1485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f20f04c32f0cbcfc0c040fc00c03f033f00c1
noncomputable def c1485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83c30fffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1485t⟩
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tl.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tr.values = true := by
  decide +kernel
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 24812161597
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f20f04c32f0cbcfc0c040fc00c03f033f00c1
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83c30fffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 1836161597
noncomputable def c1487tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcf3f03fccff30fc00c00f003f0cfc
noncomputable def c1487tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf23ccbf3233cbc3203043c130c8332
noncomputable def c1487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1487tll c1487tlr
noncomputable def c1487trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3cfbf3e03fbc3effc803e30f833e
noncomputable def c1487trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcfff0c3cf3f3c3c30ff8ffefff8fc3
noncomputable def c1487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1487trl c1487trr
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1487t⟩
theorem c1487tll_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tll.values = true := by
  decide +kernel
theorem c1487tlr_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tlr.values = true := by
  decide +kernel
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1487tll c1487tlr (by decide +kernel) c1487tll_closed c1487tlr_closed
theorem c1487trl_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487trl.values = true := by
  decide +kernel
theorem c1487trr_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487trr.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1487trl c1487trr (by decide +kernel) c1487trl_closed c1487trr_closed
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 4396161597
noncomputable def c1488tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32017c96001e2f252580078bc011278d62f16f580078bc0000000060000045871800008001e29092580078bc
noncomputable def c1488tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c960001e78002458748e5bd60001e780001e2c38201120000e09eb7800038292de0000e08002000048e
noncomputable def c1488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51261953) c1488tll c1488tlr
noncomputable def c1488trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12478d5719f2900075c694a4001d7196f900075c6011278b1e7889780f1ab292de001d71892900075c6
noncomputable def c1488trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x94a403c64bc92900f192f7ca403c64bc04900f192f000003c584c00246b192792de03c64bd6f900f192f
noncomputable def c1488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 628542609366) c1488trl c1488trr
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2552686970782) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf1a80f13c59161c0038000), (unpackWindows 13 3 5 0x4a527ca449496f9009292df292df25924b5bd602240020000), c1488t⟩
theorem c1488tll_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tll.values = true := by
  decide +kernel
theorem c1488tlr_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tlr.values = true := by
  decide +kernel
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51261953) c1488tll c1488tlr (by decide +kernel) c1488tll_closed c1488tlr_closed
theorem c1488trl_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488trl.values = true := by
  decide +kernel
theorem c1488trr_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488trr.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 628542609366) c1488trl c1488trr (by decide +kernel) c1488trl_closed c1488trr_closed
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2552686970782) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 5676161597
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc8fff23c0c800320c0c80f320030430fc0fff00cf0000c000f0003f003c1
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c00cf0003c0f0f0333c000300f0c00fe0c0f83f3e033f80fc3
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 8236161597
noncomputable def c1490tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00fc33f3cfc0cf0f3c00c033003c3f3c
noncomputable def c1490tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8f32fcc8cf230cbc32fff00c10f04332
noncomputable def c1490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1490tll c1490tlr
noncomputable def c1490trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbf3e03f8cfef0f833effc803e30f8f3e
noncomputable def c1490trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf0f0c0cf3ffbffe030cccf
noncomputable def c1490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1490trl c1490trr
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1490t⟩
theorem c1490tll_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tll.values = true := by
  decide +kernel
theorem c1490tlr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tlr.values = true := by
  decide +kernel
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1490tll c1490tlr (by decide +kernel) c1490tll_closed c1490tlr_closed
theorem c1490trl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490trl.values = true := by
  decide +kernel
theorem c1490trr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490trr.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1490trl c1490trr (by decide +kernel) c1490trl_closed c1490trr_closed
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 10796161597
noncomputable def c1491tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c00f003f3cfc
noncomputable def c1491tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233c83320f04c32f0c8f32
noncomputable def c1491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1491tll c1491tlr
noncomputable def c1491trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1491trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3fffef3f83fe3ff83c3
noncomputable def c1491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1491trl c1491trr
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1491t⟩
theorem c1491tll_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tll.values = true := by
  decide +kernel
theorem c1491tlr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tlr.values = true := by
  decide +kernel
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1491tll c1491tlr (by decide +kernel) c1491tll_closed c1491tlr_closed
theorem c1491trl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491trl.values = true := by
  decide +kernel
theorem c1491trr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491trr.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1491trl c1491trr (by decide +kernel) c1491trl_closed c1491trr_closed
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 12076161597
noncomputable def c1492tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c100c8ffcfff00c133f3cfc00c00f003f03fc
noncomputable def c1492tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ff2ffc803efcc8cf2f0c83323ccbcf2
noncomputable def c1492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1492tll c1492tlr
noncomputable def c1492trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c1492trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f0f3cfcff03c30f0f0c00f303cf0f
noncomputable def c1492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1492trl c1492trr
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1492t⟩
theorem c1492tll_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tll.values = true := by
  decide +kernel
theorem c1492tlr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tlr.values = true := by
  decide +kernel
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1492tll c1492tlr (by decide +kernel) c1492tll_closed c1492tlr_closed
theorem c1492trl_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492trl.values = true := by
  decide +kernel
theorem c1492trr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492trr.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1492trl c1492trr (by decide +kernel) c1492trl_closed c1492trr_closed
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 14636161597
noncomputable def c1493tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c00f003f3cfc
noncomputable def c1493tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233c83320f04c32f0c8f32
noncomputable def c1493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1493tll c1493tlr
noncomputable def c1493trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1493trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffffef3f83fe3ff83c3
noncomputable def c1493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1493trl c1493trr
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1493t⟩
theorem c1493tll_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tll.values = true := by
  decide +kernel
theorem c1493tlr_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tlr.values = true := by
  decide +kernel
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1493tll c1493tlr (by decide +kernel) c1493tll_closed c1493tlr_closed
theorem c1493trl_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493trl.values = true := by
  decide +kernel
theorem c1493trr_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493trr.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1493trl c1493trr (by decide +kernel) c1493trl_closed c1493trr_closed
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 17196161597
noncomputable def c1494tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c00f003f3cfc
noncomputable def c1494tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233c83320f04c32f0c8f32
noncomputable def c1494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1494tll c1494tlr
noncomputable def c1494trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1494trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffffef3f83fe3ff83c3
noncomputable def c1494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1494trl c1494trr
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1494t⟩
theorem c1494tll_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tll.values = true := by
  decide +kernel
theorem c1494tlr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tlr.values = true := by
  decide +kernel
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1494tll c1494tlr (by decide +kernel) c1494tll_closed c1494tlr_closed
theorem c1494trl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494trl.values = true := by
  decide +kernel
theorem c1494trr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494trr.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1494trl c1494trr (by decide +kernel) c1494trl_closed c1494trr_closed
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 18476161597
noncomputable def c1495tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ffcfff00c133f3cfc00c00f003f03fc
noncomputable def c1495tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ff2ffc803efcc8cf2f0c83323ccbcf2
noncomputable def c1495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1495tll c1495tlr
noncomputable def c1495trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c1495trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3ff30c3c3ff0ccff
noncomputable def c1495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c1495trl c1495trr
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1495t⟩
theorem c1495tll_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tll.values = true := by
  decide +kernel
theorem c1495tlr_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tlr.values = true := by
  decide +kernel
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1495tll c1495tlr (by decide +kernel) c1495tll_closed c1495tlr_closed
theorem c1495trl_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495trl.values = true := by
  decide +kernel
theorem c1495trr_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495trr.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c1495trl c1495trr (by decide +kernel) c1495trl_closed c1495trr_closed
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 21036161597
noncomputable def c1496tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff00fc00c00f00fc0cfc
noncomputable def c1496tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233c83320f04c32f0c8f32
noncomputable def c1496tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1496tll c1496tlr
noncomputable def c1496trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1496trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffffef3f83fe3ff83c3
noncomputable def c1496tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1496trl c1496trr
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1496t⟩
theorem c1496tll_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tll.values = true := by
  decide +kernel
theorem c1496tlr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tlr.values = true := by
  decide +kernel
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1496tll c1496tlr (by decide +kernel) c1496tll_closed c1496tlr_closed
theorem c1496trl_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496trl.values = true := by
  decide +kernel
theorem c1496trr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496trr.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1496trl c1496trr (by decide +kernel) c1496trl_closed c1496trr_closed
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 23596161597
noncomputable def c1497tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff00fc00c00f00fc0cfc
noncomputable def c1497tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233c83320f04c32f0c8f32
noncomputable def c1497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1497tll c1497tlr
noncomputable def c1497trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf8c3e3fcbff200fbc3e
noncomputable def c1497trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffffef3f83fe3ff83c3
noncomputable def c1497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1497trl c1497trr
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1497t⟩
theorem c1497tll_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tll.values = true := by
  decide +kernel
theorem c1497tlr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tlr.values = true := by
  decide +kernel
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1497tll c1497tlr (by decide +kernel) c1497tll_closed c1497tlr_closed
theorem c1497trl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497trl.values = true := by
  decide +kernel
theorem c1497trr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497trr.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1497trl c1497trr (by decide +kernel) c1497trl_closed c1497trr_closed
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 24876161597
noncomputable def c1498tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c00f003f3cfc
noncomputable def c1498tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233c83320f04c32f0c8f32
noncomputable def c1498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1498tll c1498tlr
noncomputable def c1498trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1498trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffffef3f83fe3ff83c3
noncomputable def c1498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1498trl c1498trr
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1498t⟩
theorem c1498tll_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tll.values = true := by
  decide +kernel
theorem c1498tlr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tlr.values = true := by
  decide +kernel
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1498tll c1498tlr (by decide +kernel) c1498tll_closed c1498tlr_closed
theorem c1498trl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498trl.values = true := by
  decide +kernel
theorem c1498trr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498trr.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1498trl c1498trr (by decide +kernel) c1498trl_closed c1498trr_closed
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 8428161597
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0cf83f33fc8f3233c803e03043fc3ff00fc00c033033f0c32
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 10988161597
noncomputable def c1500tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c00f003f3cfc
noncomputable def c1500tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233c83320f04c32f0c8f32
noncomputable def c1500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1500tll c1500tlr
noncomputable def c1500trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1500trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3fffef3f83fe3ff83f3
noncomputable def c1500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1500trl c1500trr
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1500t⟩
theorem c1500tll_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tll.values = true := by
  decide +kernel
theorem c1500tlr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tlr.values = true := by
  decide +kernel
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1500tll c1500tlr (by decide +kernel) c1500tll_closed c1500tlr_closed
theorem c1500trl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500trl.values = true := by
  decide +kernel
theorem c1500trr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500trr.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1500trl c1500trr (by decide +kernel) c1500trl_closed c1500trr_closed
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 21228161597
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32fff00c10f07cfc0ff00fc00c03f033f0ffc
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83f30fffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 23788161597
noncomputable def c1502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc803e0f04c32f0cbcfc3ff00fc00c03f033f00c1
noncomputable def c1502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0fcc3fff3f83fef0f80fe33f8ffe
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1502t⟩
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  decide +kernel
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 812169597
noncomputable def c1503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0370c13307cc103f30fc00c3030c0f00c1
noncomputable def c1503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0f8cf3f334c3200fbcf3
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1503t⟩
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tl.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tr.values = true := by
  decide +kernel
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 812185597
noncomputable def c1504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcc03ec0fb3f3f3370c133370fc00c00fc0304c32
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1504t⟩
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  decide +kernel
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 812257597
noncomputable def c1505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3200fbffd0ff4ffdc0c8cfd0307c3d03f003033c3cf0f007cfd
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1505t⟩
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  decide +kernel
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 8556161597
noncomputable def c1506tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc03f0cfcf3f0f3c00c03300cf3f3c
noncomputable def c1506tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3cbc32fff00c130c8f32
noncomputable def c1506tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1506tll c1506tlr
noncomputable def c1506trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffefcf8cfef3f833e00f8c3ef0f8f3e
noncomputable def c1506trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf03cc3f3033fccf
noncomputable def c1506tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1506trl c1506trr
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1506t⟩
theorem c1506tll_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tll.values = true := by
  decide +kernel
theorem c1506tlr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tlr.values = true := by
  decide +kernel
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1506tll c1506tlr (by decide +kernel) c1506tll_closed c1506tlr_closed
theorem c1506trl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506trl.values = true := by
  decide +kernel
theorem c1506trr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506trr.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1506trl c1506trr (by decide +kernel) c1506trl_closed c1506trr_closed
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 11116161597
noncomputable def c1507tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c00f003f3cfc
noncomputable def c1507tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233c83320f04c32f0c8f32
noncomputable def c1507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1507tll c1507tlr
noncomputable def c1507trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1507trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3fffef3f83fe3ff83f3
noncomputable def c1507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1507trl c1507trr
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1507t⟩
theorem c1507tll_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tll.values = true := by
  decide +kernel
theorem c1507tlr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tlr.values = true := by
  decide +kernel
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1507tll c1507tlr (by decide +kernel) c1507tll_closed c1507tlr_closed
theorem c1507trl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507trl.values = true := by
  decide +kernel
theorem c1507trr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507trr.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1507trl c1507trr (by decide +kernel) c1507trl_closed c1507trr_closed
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 21356161597
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32fff00c10f07cfc0ff00fc00c03f033f0ffc
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83f30fffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 23916161597
noncomputable def c1509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f200f83c130cbc3233f3cfc00c03f003f00c1
noncomputable def c1509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0fcc3fff3f83fef0f80fe33f8ffe
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1509t⟩
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tl.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tr.values = true := by
  decide +kernel
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 4780161597
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3fcc3f3cfcfff300fb0c130cb0fc00c00fc030703e
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 15020161597
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc03e0fcc0c100c3c3c03f0c32
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 23980161597
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3e30cbc320fcbcfc03040fc00c03f033f03c1
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3f333fc3ff0ff8ffe03f8cfef3fbffe
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 2348161597
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc320304ffcfff03c10ff0cfcf3f00fc00c03f0c3f33fc
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcfffcc3f33fcc3cf3ffbcfe0ff80fe30fbc3e33fbffe
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 4908161597
noncomputable def c1514tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2000048e000878b523a4b780003820001168c8040448000382aade0000e0ab2580078bc4d56001e2f000200078a4000000006000001e2d1809496001e2f00000003201
noncomputable def c1514tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d6403c64bc89a80f192f000003c5a4e52900f192faca403c64beb2900075c64d64001d71804480f1ab6ac960001e79355800079e94a4001d71889a80075c6
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2552686970782) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e278b40038000), (unpackWindows 10 3 5 0x89aa6b2aca52949355d64b949602240020000), c1514t⟩
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tl.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tr.values = true := by
  decide +kernel
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2552686970782) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 6188161597
noncomputable def c1515tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2000058edb660000e0bcbd8000382c7b004f7ce40005e232015ef004f7ce40458000382c796001efb37870009ed0f61c0027b400020007bac000000006000001ef11805eda001ef300000003201
noncomputable def c1515tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x31ec000775f22f603df0dd7bc000775fde3c03df0bf7870000a1ff61c000287fd8f00f7c2fc3a8000120f78f00095f6f63c00257d804580f7dc65eda000267b1e58000da622f6001db7800000f7893
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 569316750) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73de200240038000), (unpackWindows 12 3 5 0xf63dbc788bde3d85ef1ec3b7872f6dc796022c0020000), c1515t⟩
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515tl.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515tr.values = true := by
  decide +kernel
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 569316750) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 8748161597
noncomputable def c1516tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00fc33f3cfc0cf0f3c00c03300fc3f3c
noncomputable def c1516tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbf3233cbcf230cbc32fff00c10f04f32
noncomputable def c1516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1516tll c1516tlr
noncomputable def c1516trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff80fe33fbcfe0cf8f3e00f8c3ef0fbf3e
noncomputable def c1516trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cffff80f30fccccf
noncomputable def c1516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1516trl c1516trr
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1516t⟩
theorem c1516tll_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tll.values = true := by
  decide +kernel
theorem c1516tlr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tlr.values = true := by
  decide +kernel
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1516tll c1516tlr (by decide +kernel) c1516tll_closed c1516tlr_closed
theorem c1516trl_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516trl.values = true := by
  decide +kernel
theorem c1516trr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516trr.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1516trl c1516trr (by decide +kernel) c1516trl_closed c1516trr_closed
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 11308161597
noncomputable def c1517tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff00fc00c00f00fc0cfc
noncomputable def c1517tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233c83320f04c32f0c8f32
noncomputable def c1517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1517tll c1517tlr
noncomputable def c1517trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1517trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3fffef3f83fe3ff83f3
noncomputable def c1517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1517trl c1517trr
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1517t⟩
theorem c1517tll_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tll.values = true := by
  decide +kernel
theorem c1517tlr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tlr.values = true := by
  decide +kernel
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1517tll c1517tlr (by decide +kernel) c1517tll_closed c1517tlr_closed
theorem c1517trl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517trl.values = true := by
  decide +kernel
theorem c1517trr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517trr.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1517trl c1517trr (by decide +kernel) c1517trl_closed c1517trr_closed
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 12588161597
noncomputable def c1518tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff3ffc03f0cfc00c00f00fc3cfc
noncomputable def c1518tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ff2ffc803efcc8cf230cbc323ccbcf2
noncomputable def c1518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1518tll c1518tlr
noncomputable def c1518trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c1518trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f0f3cfcff03c30f0fcc00f303cf0f
noncomputable def c1518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1518trl c1518trr
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1518t⟩
theorem c1518tll_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tll.values = true := by
  decide +kernel
theorem c1518tlr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tlr.values = true := by
  decide +kernel
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1518tll c1518tlr (by decide +kernel) c1518tll_closed c1518tlr_closed
theorem c1518trl_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518trl.values = true := by
  decide +kernel
theorem c1518trr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518trr.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1518trl c1518trr (by decide +kernel) c1518trl_closed c1518trr_closed
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
