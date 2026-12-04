import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def c394M : Machine 4 := unpackMachine4 715195277
noncomputable def c394tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6c2a004e170096807385c6b5a004e172ad6801385c855a004e17000480649984c2a000e6e1b0a8000998000000006020aa8000998ac2a00026612d6801385c
noncomputable def c394tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac140000c080000064302026001cef560a500003026c140000c09ad80013bd5ab60004ef55b050013bd50000000c8040000c93ba54b60004ef561580013bd5
noncomputable def c394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1221146716) c394tll c394tlr
noncomputable def c394trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b60001aaaead80006aab000049dd20db050006aab4b60001aaad2d8000354e0260019153aad8000054e4c14000dc49ad8000054e856000015380000c86483
noncomputable def c394trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b0a82776c3001239ddb0dad682776c3ab5a09ddb0e15682776c3ab6009deaac09682776c3026001baaad2d80277aab6b6009deaad2d682776c3
noncomputable def c394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2291365079723) c394trl c394trr
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1856768050446) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6498073002601900018000), (unpackWindows 14 3 5 0x1b0ac2b0ab60d6c12d80130855b56b5ad6a5ad025ad8280048000), c394t⟩
theorem c394tll_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tll.values = true := by
  decide +kernel
theorem c394tlr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tlr.values = true := by
  decide +kernel
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1221146716) c394tll c394tlr (by decide +kernel) c394tll_closed c394tlr_closed
theorem c394trl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trl.values = true := by
  decide +kernel
theorem c394trr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trr.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2291365079723) c394trl c394trr (by decide +kernel) c394trl_closed c394trr_closed
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1856768050446) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 724795277
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330fcc302c03b30e33300c100c0c303cc00fd
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 727995277
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3cc3803300380020c0b00e03040013004f3000c0c3033300fd
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 743995277
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc03f3300f80cfd00c08c33ecc30730010030430cc000c033300f3333cc1
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 756795277
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ccc3f30cf000c0c303cc0ff0
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3fe00cf33e0ff4302c0fb0fe
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 759995277
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330fcc33e0c0b03eccf80c13304f3000c0c3033300fd
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 1985595297
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccc003070ff0c33c303f00c3300f300fcc00330000c300300ccc300f0
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30f33c3cc00f030cc03f30303c03020cc08cfc103304c3c1033f43f02
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 8385595297
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3c30200cc3f333300c100c0c303cc00fd
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 10945595297
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03f30f0fcc30200cc00f00080c103f4f3000c0c303330c02
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 17345595297
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300fcc33f030cf30c2cf30803f3cc00800c1033f430cc000c033300f3300302
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 2) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 21185595297
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ccc3f30cf000c0c303cc0ff0
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3fc3f30ff430200cf03f
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 23745595297
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd0c08fcc03040fd33c0ff000c0c303cc0ccc
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc33fccff0ff0ccc3f33308fc200cf03f
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 8385595437
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfc3cf3f3cf0f0ff0ffc033c33c0f30fcc3c3000c0c300cc3cf0
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf00cfffd0c083f30ff4cfdf3f40c13ff3ffc03f4ffd
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 9665595437
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf43010304ffcfcf0cfcf3f3ffc
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0bffd000bcfdfcf40fd33f4ffd
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf03cc3f3033fccf
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 21185595437
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0ffc33f3c3cfcf3cfc0fc3f30f3c3c3000c0c303cc3ff0
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3f30c080330fffcfd3ff40fd03043c133f7ffd
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 22465595437
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff0cfcf0f3f3cf3f3f30f3c3c3000c0c303cc3ff0
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3f30c080330ffc3fd3ff4cfd0f040fdf3f7ffd
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 12225595457
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f333c03303f43020fcc0c1f0f4f3000c0c3033f3f3d
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 16065595457
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcccff03f430200cc0c1f0f4f3000c0c3033f3f3d
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 21185595457
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3dfcf4ffc03043c10fc0cfc00c0c303cc03fc
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3fffff430233f7cfd3ff4033
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 22465595457
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf40c1f0f4cfc00c0c303cc0ffc
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fc302f3f43fdfff4033
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 25025595457
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf40c1f0f4cfc00c0c303cc0ffc
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc033f3f7ffd0c083f3
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 708795477
noncomputable def c415tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3c0f0333c03f30000c3c0300ccc0c0f0
noncomputable def c415tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30430fc0f3f0cff030fc3c3f003fc3cff0
noncomputable def c415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c415tll c415tlr
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccff0e030cc0f0e0cc38f30e0fc380f02033f403020ff0433c13cf040fc13ff04f00e
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c415t⟩
theorem c415tll_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tll.values = true := by
  decide +kernel
theorem c415tlr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tlr.values = true := by
  decide +kernel
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c415tll c415tlr (by decide +kernel) c415tll_closed c415tlr_closed
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 731195477
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc3f3f03800e303bf0e00080c103f4f3000c0c3033f0302
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 743995477
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff3e00cfc3e0c08c3e3cfbcc1fc040c133f003030c0f30f0040fd
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 756795477
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330fcc302f0fbf3e33f00c100c0c303cc00fd
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 763195477
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd0c08ffc03040fd33c0ff000c0c303cc0cfc
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfffe00cc333f3f83fef0fbf3e33f8ffe
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 8385595497
noncomputable def c420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3ff3ffc0304cfc0cf0f3cfcf3cfc
noncomputable def c420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c420tll c420tlr
noncomputable def c420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cff3333cc302f3f4ffdfff4033
noncomputable def c420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3ff0f3fcfff3f03fccf
noncomputable def c420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c420trl c420trr
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c420t⟩
theorem c420tll_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tll.values = true := by
  decide +kernel
theorem c420tlr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tlr.values = true := by
  decide +kernel
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c420tll c420tlr (by decide +kernel) c420tll_closed c420tlr_closed
theorem c420trl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trl.values = true := by
  decide +kernel
theorem c420trr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trr.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c420trl c420trr (by decide +kernel) c420trl_closed c420trr_closed
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 9665595497
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff03ff0f00cc0020c083f330f43010304f3000c0c3033f00fd
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 17345595497
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cfc3f3f30803330fc30203f7c0233f003030c0f300307f02
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 21185595497
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfc30200cc3f333f00c100c0c303cc00fd
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 22465595497
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03043c103f4cfc00c0c303cc0ffc
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fffc3f0c080330fcff3f
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 782251217
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc00f303038030e030cc30c10c0343301000c0c030003040302
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 2) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 8462259217
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03070c1330730100c30013004f01
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00cc33303cc00e30083023c0830e
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 21262259217
noncomputable def c427tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c07f01f004301cc04001c0070f000c00f033c0c01
noncomputable def c427tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c340cd303430dcc34fc100343c1c304cc1cf0700d
noncomputable def c427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c427tll c427tlr
noncomputable def c427trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00e0c0b3023c08002c00b3cd33343cd3f34c02
noncomputable def c427trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff33303cc3f3c0ccc330c3b30e00cc333
noncomputable def c427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c427trl c427trr
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c427t⟩
theorem c427tll_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tll.values = true := by
  decide +kernel
theorem c427tlr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tlr.values = true := by
  decide +kernel
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c427tll c427tlr (by decide +kernel) c427tll_closed c427tlr_closed
theorem c427trl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427trl.values = true := by
  decide +kernel
theorem c427trr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427trr.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c427trl c427trr (by decide +kernel) c427trl_closed c427trr_closed
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 782267217
noncomputable def c428tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc304f3010030700c13c0043301000c03001cc0073301
noncomputable def c428tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300e0003b000e3003b03020c034c00200c08c302
noncomputable def c428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c428tll c428tlr
noncomputable def c428trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03330c380033c00cc030ec3038cc0e0f03b030e
noncomputable def c428trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3c0cccc333003cc3c33030cf0c33330cc0333
noncomputable def c428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c428trl c428trr
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c428t⟩
theorem c428tll_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tll.values = true := by
  decide +kernel
theorem c428tlr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tlr.values = true := by
  decide +kernel
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c428tll c428tlr (by decide +kernel) c428tll_closed c428tlr_closed
theorem c428trl_closed : every (GhostNGram.checkLocal c428M c428S 2) c428trl.values = true := by
  decide +kernel
theorem c428trr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428trr.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c428trl c428trr (by decide +kernel) c428trl_closed c428trr_closed
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 2) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 782275217
noncomputable def c429tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c13cc0400c1c03043301000c03001cc0073301
noncomputable def c429tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303b000e30038c3020c0340302c0c08000e
noncomputable def c429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c429tll c429tlr
noncomputable def c429trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc0033c00cf030e330383c0e00c38c30e
noncomputable def c429trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ccc333003cc0333c30cccc330f0cf0333
noncomputable def c429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c429trl c429trr
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199694) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c429t⟩
theorem c429tll_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tll.values = true := by
  decide +kernel
theorem c429tlr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tlr.values = true := by
  decide +kernel
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c429tll c429tlr (by decide +kernel) c429tll_closed c429tlr_closed
theorem c429trl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429trl.values = true := by
  decide +kernel
theorem c429trr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429trr.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c429trl c429trr (by decide +kernel) c429trl_closed c429trr_closed
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199694) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 782331237
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0f430c13c304303d3c0303301000c3c0303c0c000c1
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cc0c3300ccc00f300c38330ecc3f403020303b330e
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 782331277
noncomputable def c431tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3043301ccc07f3010c0073001000c0f0303c033f001
noncomputable def c431tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003b0302f0c08000e0c3f7c0020c30730c10c0f40302
noncomputable def c431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c431tll c431tlr
noncomputable def c431trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00cf030ef0c380033f3038fc0e3c0380c0ec3038030e
noncomputable def c431trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03cf0333f0ccc00f3f30ccfc333c0cc0c33c30cc0333
noncomputable def c431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c431trl c431trr
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c431t⟩
theorem c431tll_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tll.values = true := by
  decide +kernel
theorem c431tlr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tlr.values = true := by
  decide +kernel
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c431tll c431tlr (by decide +kernel) c431tll_closed c431tlr_closed
theorem c431trl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trl.values = true := by
  decide +kernel
theorem c431trr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trr.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c431trl c431trr (by decide +kernel) c431trl_closed c431trr_closed
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 782331297
noncomputable def c432tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10cc073301fcc043001000c0f0303c0333001
noncomputable def c432tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000ec0c0bc3020003830fd0c30730c10c0f40302
noncomputable def c432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c432tll c432tlr
noncomputable def c432trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30033c0c3bc30e000ccfc0e0303b0c0ef3038030e
noncomputable def c432trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3c0ccfc333003ccfc33030cf0c33f30cc0333
noncomputable def c432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c432trl c432trr
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c432t⟩
theorem c432tll_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tll.values = true := by
  decide +kernel
theorem c432tlr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tlr.values = true := by
  decide +kernel
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c432tll c432tlr (by decide +kernel) c432tll_closed c432tlr_closed
theorem c432trl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trl.values = true := by
  decide +kernel
theorem c432trr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trr.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c432trl c432trr (by decide +kernel) c432trl_closed c432trr_closed
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 782331337
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3004f013c33f0cf33000c3033f3000c3c30f3c3c0c
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33303cc00e0c3803333f4ffd3304c3d3cf4302
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 782331497
noncomputable def c434tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1c03043301ccc07f3010c0073001000c0f0303c0f3f001
noncomputable def c434tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c038000ec003bc00e00c0b0302cc304303d0c3f7c302
noncomputable def c434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c434tll c434tlr
noncomputable def c434trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30033f00cf030ef0c3800333f03bfc0e0303b0c0ef3038030e
noncomputable def c434trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03cf0333f0ccc00f33f0cffc33030cf0c33f30cc0333
noncomputable def c434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c434trl c434trr
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fcc00), c434t⟩
theorem c434tll_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tll.values = true := by
  decide +kernel
theorem c434tlr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tlr.values = true := by
  decide +kernel
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c434tll c434tlr (by decide +kernel) c434tll_closed c434tlr_closed
theorem c434trl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434trl.values = true := by
  decide +kernel
theorem c434trr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434trr.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c434trl c434trr (by decide +kernel) c434trl_closed c434trr_closed
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 782331537
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf01fff0c010ff0cfcf3f0ffcf0f03f0ffc3f3000c3c30f3c3f3c
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f300cc00e0c383333ff4f3d33f4fc133043c130f4302
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 2062347217
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc300f030cc0c0e00c3803333c00830c10c0f43301000c0c030003040302
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 14862347217
noncomputable def c437tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c304f013007c01fc07f3033c3c3000c0c303cc3cf0
noncomputable def c437tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x302cc0bffdcff4ffdf008cfdf3f40fd30f4f3dc3f43fd
noncomputable def c437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c437tll c437tlr
noncomputable def c437trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cce00cff0ecc38f0e3338c0ef03800efc0bcc2c03830e
noncomputable def c437trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3fc0fcc3fccfc0f3c3cc33330cfc33cccc03f
noncomputable def c437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c437trl c437trr
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c437t⟩
theorem c437tll_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tll.values = true := by
  decide +kernel
theorem c437tlr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tlr.values = true := by
  decide +kernel
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c437tll c437tlr (by decide +kernel) c437tll_closed c437tlr_closed
theorem c437trl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437trl.values = true := by
  decide +kernel
theorem c437trr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437trr.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c437trl c437trr (by decide +kernel) c437trl_closed c437trr_closed
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 782355217
noncomputable def c438tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c1ccc07f30100307f001000c03001cc0043301
noncomputable def c438tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00e0003b000ef003b0302cc304303d00c0bc302
noncomputable def c438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c438tll c438tlr
noncomputable def c438trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c033f0c380033c00cc030ec303bcc0e3f03b030e
noncomputable def c438trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3c0ccfc333003ccfc33030cf0c33f30cc0333
noncomputable def c438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c438trl c438trr
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c438t⟩
theorem c438tll_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tll.values = true := by
  decide +kernel
theorem c438tlr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tlr.values = true := by
  decide +kernel
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c438tll c438tlr (by decide +kernel) c438tll_closed c438tlr_closed
theorem c438trl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438trl.values = true := by
  decide +kernel
theorem c438trr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438trr.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c438trl c438trr (by decide +kernel) c438trl_closed c438trr_closed
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 782371277
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0f30c38302003803330f40c13304c0100c00cc3c04f3d
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 782371437
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3004ffcfff3cfc03f0cfc0ff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303cc30e0c0800e00ccffd33f7cfd30f40c13304fc13cf7ffd
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 782371477
noncomputable def c441tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10cc0733013cc043001000c000fcc03f33001
noncomputable def c441tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00e30c08000ec003803020c30730c10c0f70302
noncomputable def c441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c441tll c441tlr
noncomputable def c441trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30033c0c38c30e000cc3c0e0303b0c0e33038030e
noncomputable def c441trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3c0cccc333003cc3c33030cf0c33330cc0333
noncomputable def c441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c441trl c441trr
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c441t⟩
theorem c441tll_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tll.values = true := by
  decide +kernel
theorem c441tlr_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tlr.values = true := by
  decide +kernel
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c441tll c441tlr (by decide +kernel) c441tll_closed c441tlr_closed
theorem c441trl_closed : every (GhostNGram.checkLocal c441M c441S 2) c441trl.values = true := by
  decide +kernel
theorem c441trr_closed : every (GhostNGram.checkLocal c441M c441S 2) c441trr.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c441trl c441trr (by decide +kernel) c441trl_closed c441trr_closed
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 2) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 2062387217
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30003c0c3300c3800ce00ccc303d00c0800c1000c033010c3040c0e
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 804651457
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc0c3e00cf803cd0c0340ccd00c0800c1003f033010c3c00030300c0333000cf030c1
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 804651597
noncomputable def c444tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc003cf3c33f03fc0f30c3c0c3000c3030ccc0cf0
noncomputable def c444tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f304c013c040c1c3f03fc0cf333c03f33fc
noncomputable def c444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c444tll c444tlr
noncomputable def c444trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff34ccdf3343cd3c37f0dff04c0df0340cd
noncomputable def c444trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcccf3f3cc3f3fcf803300f833e3cf80f3
noncomputable def c444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c444trl c444trr
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c444t⟩
theorem c444tll_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tll.values = true := by
  decide +kernel
theorem c444tlr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tlr.values = true := by
  decide +kernel
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c444tll c444tlr (by decide +kernel) c444tll_closed c444tlr_closed
theorem c444trl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444trl.values = true := by
  decide +kernel
theorem c444trr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444trr.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c444trl c444trr (by decide +kernel) c444trl_closed c444trr_closed
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 804667237
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3300cf800fe00c080ccd00f340c3e00304300c0cc043330000c0c0300c3c030c1
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 804667297
noncomputable def c446tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330010cc0430f0cc3c0300c0ccc33330000c03030cc0c0f330
noncomputable def c446tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3340ccdc3334cccd0033700cd3cc0400c1c0304c0cd
noncomputable def c446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c446tll c446tlr
noncomputable def c446trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c3e330fb003e300f80c3ec0c08c302c0f34c3cd00c08003e
noncomputable def c446trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc0c33c30cccc33003fb00fe00cfb033e30cf8c033
noncomputable def c446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c446trl c446trr
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c446t⟩
theorem c446tll_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tll.values = true := by
  decide +kernel
theorem c446tlr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tlr.values = true := by
  decide +kernel
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c446tll c446tlr (by decide +kernel) c446tll_closed c446tlr_closed
theorem c446trl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trl.values = true := by
  decide +kernel
theorem c446trr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trr.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c446trl c446trr (by decide +kernel) c446trl_closed c446trr_closed
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 804667497
noncomputable def c447tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00433010c3c330f00c0f03330cccc33030000c03030fc0c3f330
noncomputable def c447tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cccd3f334f0cd033370ccd0033700cdfcc0400c1c0307c0cd
noncomputable def c447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c447tll c447tlr
noncomputable def c447trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ec30fb003ef00f8f03ec0c0bc302c0f37c3cd00c08003e
noncomputable def c447trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc333f0ccf033030cf0c33f0cf800fe3f0f8033ec0cfb00fe
noncomputable def c447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248894) c447trl c447trr
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c447t⟩
theorem c447tll_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tll.values = true := by
  decide +kernel
theorem c447tlr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tlr.values = true := by
  decide +kernel
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c447tll c447tlr (by decide +kernel) c447tll_closed c447tlr_closed
theorem c447trl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trl.values = true := by
  decide +kernel
theorem c447trr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trr.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248894) c447trl c447trr (by decide +kernel) c447trl_closed c447trr_closed
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 2084675217
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c033003c3020f040cd00f8f010fc0c013cc003030c033003c00c1
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 4644675217
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340c133040cd33c0c0100c0c303cc0f01
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0ccc00f0c3c33e0c080c200f8033
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 17444675217
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f00cc03f33083023c0803e0334f010304f3000c0c303004c02
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 804731237
noncomputable def c451tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f0303c3c0f00cfc0f330000c03330cccc3f330
noncomputable def c451tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccfcc30c0ccf0333330cfcfc3000c0cc30f30c
noncomputable def c451tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c451tlll c451tllr
noncomputable def c451tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c1fcc0400c1c030733013cf33f3cc0cc04f301
noncomputable def c451tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3f7ccfd0f3f70cfd3cf07f3c1033f4ccfd
noncomputable def c451tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c451tlrl c451tlrr
noncomputable def c451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c451tll c451tlr
noncomputable def c451trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffd0fff73ffd3fff4cffdff3f40ffdc3ff7cffd
noncomputable def c451trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f8cc3ef30f80c3ec0c08c302f0c0b0c3e
noncomputable def c451trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c451trll c451trlr
noncomputable def c451trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3ef3cf83f3ecfcfb0f3e3f0fbfc3e03cf8cf3e
noncomputable def c451trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0cf3c333f0cfcc33030cf0c33330cc3c33
noncomputable def c451trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261950) c451trrl c451trrr
noncomputable def c451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212030) c451trl c451trr
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c451t⟩
theorem c451tlll_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tlll.values = true := by
  decide +kernel
theorem c451tllr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tllr.values = true := by
  decide +kernel
theorem c451tll_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c451tlll c451tllr (by decide +kernel) c451tlll_closed c451tllr_closed
theorem c451tlrl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tlrl.values = true := by
  decide +kernel
theorem c451tlrr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tlrr.values = true := by
  decide +kernel
theorem c451tlr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c451tlrl c451tlrr (by decide +kernel) c451tlrl_closed c451tlrr_closed
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c451tll c451tlr (by decide +kernel) c451tll_closed c451tlr_closed
theorem c451trll_closed : every (GhostNGram.checkLocal c451M c451S 2) c451trll.values = true := by
  decide +kernel
theorem c451trlr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451trlr.values = true := by
  decide +kernel
theorem c451trl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c451trll c451trlr (by decide +kernel) c451trll_closed c451trlr_closed
theorem c451trrl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451trrl.values = true := by
  decide +kernel
theorem c451trrr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451trrr.values = true := by
  decide +kernel
theorem c451trr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261950) c451trrl c451trrr (by decide +kernel) c451trrl_closed c451trrr_closed
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212030) c451trl c451trr (by decide +kernel) c451trl_closed c451trr_closed
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 804731297
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f4c0fdcc004330100307300c3c030f030000c330300ccc0330c
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33303cc0c3e300cfc03300c08c03e0c3f730fd033f7c03e
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 804731497
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03dfc004330100307f03c000c3f0300ccc0333c
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3030fbf033030ccf03efc3f40cfd00c0bf03e
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 804747237
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c1033f4330100304f0c13c3c3f0f0000c3c0300ccc3f00c
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cff33e3c3fbf0fe030f8333e3cff7f3fd00c08f33e
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 804747297
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f4f0fdf03f433010030430fdfc03033303c3c0f030000c33030fc0c33001
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c033030cc333efc0f80c3e3c3fbc03ecc0fb33fd033f433fd00c08f03e
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 804747337
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf010307f0c3033c0c3007f30f3c3c3000c0c303cc000c
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f8033f0f8f3efcf830200f8ffd33f7cfdfff4c3e
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 804747457
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f010307c01fcf0c013c07f30f3c3c3000c0c303cc3c3c
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe00ccf3e30fbc3efcfbffd0c0bcfd03f4cfd3ff403e
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 804747497
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f4330100304f0fd3c3c3f03c000c3f0300ccc3f001
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc330ccf8f0fefc0cff03e0cff403023c0f80c3e
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 804747537
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3004ffcfff3cfcfcf0cfc0ff3ff0f3c03f03cc003030c3c30fcc3c3c
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcfefff8f3e30fbc3efcf83023ff7ffd33f40c10f040fdf3f403e
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 4644755217
noncomputable def c460tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc040c13007c013c07f3033c3c3000c0c303cc3cf0
noncomputable def c460tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0083023ff7ffd000bcfd0ff70fdf3040fd33f73fd
noncomputable def c460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c460tll c460tlr
noncomputable def c460trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf033ccf8f3efcfb03e30fb0c23c0bf0200fbc3e
noncomputable def c460trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0f3c3ff0f003f00ff0ccf33fcccc0f
noncomputable def c460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c460trl c460trr
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c460t⟩
theorem c460tll_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tll.values = true := by
  decide +kernel
theorem c460tlr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tlr.values = true := by
  decide +kernel
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c460tll c460tlr (by decide +kernel) c460tll_closed c460tlr_closed
theorem c460trl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460trl.values = true := by
  decide +kernel
theorem c460trr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460trr.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c460trl c460trr (by decide +kernel) c460trl_closed c460trr_closed
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 17444755217
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f00ccc3ff308302fc0803e03f4f010304f3000c0c303007c02
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 5931051217
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c00f30303c0c33030f8033e00ccc33020c0340302003040030300c033010c30430c2
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 18731051217
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c2fc30bf00d00c08330200304f0c1000c3c0300cc07f0c1
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff0f3030fc333f030cc33330ccf8f33efccf8f0f3
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 25131051217
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc13034f010304cc1c3c33f000c3030ccc0c01
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc33e00cc0f33308fc230083023c0803e
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 814251217
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cc33333c3cff33e0ccf8f33e030cc0302fc307f00d003040030f00c033013c3040c3e
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 814267217
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302f037f0dc00bf010307c0100c0c013c07cc1
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33f3ccc33f0ccf333cfbf3e00f8c3ef0f8033
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 814275217
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fb303efc0340302f00f8330100304f001000c33001fc004f0c1
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33333c3ccf033fc0cc0c33cccfbc033fc0f80c3e0ccfb3033
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 814291237
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf037f0d3307f010307cc1f007c0c300733000c30303030f01
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccf3330cfc33fcccf3efcfbc3e00f8c3e0cf8033
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 814291337
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf037f0dfc040c1f304c01f004c0c00c000cf030f01
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33f3ccc33f0ccf333cfbf3e00f8c3ef0f8033
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 814291357
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0df307f01030400df0040013004c0c00c000cf030f01
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33f3cfc3300ccc333ccfc3e3cf803e000830230fbf3e
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 814291377
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0dfc37f010307cc13007c0100c0c0cf030f01
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33f3ccc33f0ccf333cfbf3e00f8c3ef0f8033
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 814291437
noncomputable def c472tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c472tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc1fc040c1f307c013cf3f3c3004f01
noncomputable def c472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c472tll c472tlr
noncomputable def c472trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3eff3430200f83cdfc34ccdf334fcd
noncomputable def c472trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc333cfbf3e00cfc33
noncomputable def c472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c472trl c472trr
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c472t⟩
theorem c472tll_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tll.values = true := by
  decide +kernel
theorem c472tlr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tlr.values = true := by
  decide +kernel
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c472tll c472tlr (by decide +kernel) c472tll_closed c472tlr_closed
theorem c472trl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472trl.values = true := by
  decide +kernel
theorem c472trr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472trr.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c472trl c472trr (by decide +kernel) c472trl_closed c472trr_closed
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 814291537
noncomputable def c473tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f3c3c00c03f030f0f3c
noncomputable def c473tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f010307c013ff3ffc3004f01
noncomputable def c473tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c473tll c473tlr
noncomputable def c473trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0c0803e30fbccdff07c0dfc37fcd
noncomputable def c473trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc33fcf803330ccf33
noncomputable def c473tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c473trl c473trr
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c473t⟩
theorem c473tll_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tll.values = true := by
  decide +kernel
theorem c473tlr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tlr.values = true := by
  decide +kernel
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c473tll c473tlr (by decide +kernel) c473tll_closed c473tlr_closed
theorem c473trl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473trl.values = true := by
  decide +kernel
theorem c473trr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473trr.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c473trl c473trr (by decide +kernel) c473trl_closed c473trr_closed
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 814291557
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0df307c0dfc07c013c040c1fcf033c3cf0c3c00c0330f0f0c01
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccfcf3f0cc03330ccf333cf8c3ef0f83023337ccd00fbf3e
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 814299217
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf037f0df30400d3034f01fc04c0100c0001f0040c1
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccfcf330cfc333cccf3efcf8c3e0c0803ef0f8033
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 814331237
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f4f0c1fc307f03dfc0303301000c3c030fc0c000c1
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f3030cc33333c3ccf33e00c080c3e0ccfbf33e
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 814331277
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f4f0c1fc0f4f0fdfc0043301000c3f030fc03000c1
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cff033030cc3333030f8333e00c08f03efc0f8f033
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 814331297
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0bc03e3c3f4f0c1fc0f7f0fd0cc04f001fc007f00c000c3f030cc00400c1
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33333c3cff033cc0ccf033030cc333ecccfbf03ecc0f8f03e030fbc033
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 814331337
noncomputable def c479tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf033cf000c3c30fcc000c
noncomputable def c479tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40c1f304f01f330c01f007f01
noncomputable def c479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c479tll c479tlr
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccf33fcccc33fcf8033f0cfc3e00f8c3efff4cfdf3f4ffd0c08f3e
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c479t⟩
theorem c479tll_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tll.values = true := by
  decide +kernel
theorem c479tlr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tlr.values = true := by
  decide +kernel
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c479tll c479tlr (by decide +kernel) c479tll_closed c479tlr_closed
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 814331497
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd00304f0c1fc0f7f001000c3f030fc0f03301
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3fc0cc0c330cccc0c3e00c08f03efc0f8333e
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 814331537
noncomputable def c481tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3cfcf0cfcf3c03f000c3c30fcc3ff0
noncomputable def c481tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1fc040c1f307c013ff3ffc3004f01
noncomputable def c481tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c481tll c481tlr
noncomputable def c481trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efff430200fbcfdf0f7f3d33f4ffd
noncomputable def c481trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc333cfbf3e00cfc33
noncomputable def c481tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c481trl c481trr
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c481t⟩
theorem c481tll_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tll.values = true := by
  decide +kernel
theorem c481tlr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tlr.values = true := by
  decide +kernel
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c481tll c481tlr (by decide +kernel) c481tll_closed c481tlr_closed
theorem c481trl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481trl.values = true := by
  decide +kernel
theorem c481trr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481trr.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c481trl c481trr (by decide +kernel) c481trl_closed c481trr_closed
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 2094347217
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x302fc307f03dfc00800c1000c3c0300cc04f0c1
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f3c3cff0f33c03c0c330ccf8f33efccf83333
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 14894347217
noncomputable def c483tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f004f01fc07cf000c3c30fcc0c01
noncomputable def c483tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0bffdf00bcfdf0f7f3d33f4ffd
noncomputable def c483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c483tll c483tlr
noncomputable def c483trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff3ef3fbc3ef30803e30f8f3e
noncomputable def c483trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffcf3f0ccf33fcccc3f
noncomputable def c483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c483trl c483trr
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c483t⟩
theorem c483tll_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tll.values = true := by
  decide +kernel
theorem c483tlr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tlr.values = true := by
  decide +kernel
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c483tll c483tlr (by decide +kernel) c483tll_closed c483tlr_closed
theorem c483trl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483trl.values = true := by
  decide +kernel
theorem c483trr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483trr.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c483trl c483trr (by decide +kernel) c483trl_closed c483trr_closed
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 814355217
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0bcc1f0f7f3d3c07f0100c0c01f0040c1
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc333ccff33fcf803330fbc3e3cf8c33
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 814371257
noncomputable def c485tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30cccf3303cc0fc0ff000c0cf0f3c3ff0
noncomputable def c485tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f43c1ff0703dfc040c13007c013c07cc1
noncomputable def c485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c485tll c485tlr
noncomputable def c485trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8ffdfff4302f3f43fdfcf40fdc3f73fd
noncomputable def c485trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf33fccfcf300ccc33f0f8f3efcfbc33
noncomputable def c485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c485trl c485trr
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c485t⟩
theorem c485tll_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tll.values = true := by
  decide +kernel
theorem c485tlr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tlr.values = true := by
  decide +kernel
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c485tll c485tlr (by decide +kernel) c485tll_closed c485tlr_closed
theorem c485trl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485trl.values = true := by
  decide +kernel
theorem c485trr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485trr.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c485trl c485trr (by decide +kernel) c485trl_closed c485trr_closed
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 814371277
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f8303e3c307f03d00c0bf0010cc07f0cc000c0f0cc3c00400c1
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33333c3ccf033fc0cc0c330ccfb333e3c0fbf03e030fb3033
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 814371337
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc040c1f007ccc3004f01fc3030c3c30c0c00c000cf030ccc
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccfcf3f0cc03330ccf333cf8c3ef0f8302f0f7f3d00fbf3e
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 814371357
noncomputable def c488tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c013f33fcc3004ccc00c00f00333ccc
noncomputable def c488tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf7fc1f0f7cc13c07f0103043c1
noncomputable def c488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c488tll c488tlr
noncomputable def c488trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30f8002fcf7cfdfff4302
noncomputable def c488trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc33fcf803330ccf33
noncomputable def c488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c488trl c488trr
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c488t⟩
theorem c488tll_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tll.values = true := by
  decide +kernel
theorem c488tlr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tlr.values = true := by
  decide +kernel
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c488tll c488tlr (by decide +kernel) c488tll_closed c488tlr_closed
theorem c488trl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488trl.values = true := by
  decide +kernel
theorem c488trr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488trr.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c488trl c488trr (by decide +kernel) c488trl_closed c488trr_closed
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 814371377
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf43020307cc1f0f7c013c07ccc00c0ccc3007f01
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f0ccf33fccff3e00cc33e30fbc3e3cf8c33
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 814371437
noncomputable def c490tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f3f3c33f3cf000c3c30fcc3ff0
noncomputable def c490tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc1fc040c1f307c013ff3ffc3004f01
noncomputable def c490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c490tll c490tlr
noncomputable def c490trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0c0803e30f8ffdfcf4cfdf3f7ffd
noncomputable def c490trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc33fcf803330ccf33
noncomputable def c490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c490trl c490trr
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c490t⟩
theorem c490tll_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tll.values = true := by
  decide +kernel
theorem c490tlr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tlr.values = true := by
  decide +kernel
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c490tll c490tlr (by decide +kernel) c490tll_closed c490tlr_closed
theorem c490trl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490trl.values = true := by
  decide +kernel
theorem c490trr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490trr.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c490trl c490trr (by decide +kernel) c490trl_closed c490trr_closed
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 814371477
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3dfcf7f010307cc13007c0100c0cfcf3f0f01
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33f3ccc33f0ccf333cfbf3e00f8c3ef0f8033
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 814371537
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f43c1ff040c13c07f01f304c013ff3ffcf3f00300fc0cfc0ff3c01
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf3f0cc03330ccf333cf8c3ef0f8302f3f7ffd00fbf3e
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 814371557
noncomputable def c493tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004ffcfff3cfc00c03f033f03fc
noncomputable def c493tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7fc1f0f7cc13c07f0103043c1
noncomputable def c493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c493tll c493tlr
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc3300ccc333cccf3e30fbc3e0c083fd3ff7ffd00fbf3e
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c493t⟩
theorem c493tll_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tll.values = true := by
  decide +kernel
theorem c493tlr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tlr.values = true := by
  decide +kernel
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c493tll c493tlr (by decide +kernel) c493tll_closed c493tlr_closed
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 814379217
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdfcf7fc1f0f4cfdf307f010307c0100c0c013c043c1
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff33cccc33f0cff33fcfbc3e3cf803efff430230f8033
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 2094387217
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3efc307f03d00c0800c1000c3c0300cc04f0c1
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f0ccccf0f3fc3cff0fe3ccfbf33e3c3f80c33
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 2) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part134
