import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c395M : Machine 4 := unpackMachine4 426833597
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330cf03030c33e330803e300cc0200f433d0cf00300cc003c0304f02
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 1066833337
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300803d0cf43cc00c033003300c1
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc33e3308fc200f8c33
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 1066833537
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f43c1fff00c100f7cfc0ff00fc00c03f033f0ffc
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc330ff8ffefff80fe33f8c3ef00803ef0fbcfe
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 8938833217
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3308c023c0803d00c0330030433d
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf3300f833e30cccf3
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 1322849297
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe003c03e300bc0230f83c100f40cc00c00f00304c3d
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 106849397
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0c0c03e300bc0230f83c100f40cc00c00f00304c3d
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 170849397
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0c0c03e300bc0230f83c100f40cc00c00f00304c3d
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 234849397
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30330f80fe0308c02f00803e00f40c10f040cc00c00f00c04c3d
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 426849397
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c3d0cf4f3d03043c100c00f0033003d
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c33e3cf80fef30803e3c0bf023308c3e
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 490849397
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x8c0230f433d3cf40c10f040cc00c00f0000403d
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0c0cc3e0cf8f3e330bcc20c08f02fc0803e
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 554849397
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x8c0230f433d3cf40c10f040cc00c00f0000403d
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0c0cc3e0cf8f3e330bcc20c08f02fc0803e
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 618849397
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f008c3d0cf4f3d03043c100c00f0033003d
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3e03f800300f8c3efc08cc2f30833e
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 874849397
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c3d0cf4f3d03043c100c00f0033003d
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc33e3cf80fef30803e3c0bf023308c3e
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 1066849397
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c3d0cf4f3d03043c100c00f0033003d
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc33e3cf80fef30803e3c0bf023308c3e
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 1130849397
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c3d0cf4f3d03043c100c00f0033003d
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc33e3cf80fef30803e3c0bf023308c3e
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 1194849397
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d300803d30f433d0c040c100c00f003303c1
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0cccc3e0cf8f3e330bcc23c0bf02030803e
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 1258849397
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30023c008003d0c0f4333d0333000c1000c000f00033003c1
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc0333033cc03f30ccf800fe3f308003e0c0f80cfe
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61634) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61634) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 1322849497
noncomputable def c412tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x116deb7310045ededcc45c57b7b731249900db4bc22e20b6f2b22b882dbcac5e64036d2f22b8b7adcac0008deb72b08b8b7adcac0000036de4000000001800001b7b5e4000037ad79092640002a6000202dbcac
noncomputable def c412tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x24996ded4f426640002b623990000ad88af2deb7b2004cb7adec822f2deb7b2171cb7adec84c92deb7b222bcededec85c73b7b7b2004cededec84c93b7b7b23324ededec822f3b7b7b23324b7adec8
noncomputable def c412tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586377710788) c412tlll c412tllr
noncomputable def c412tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x24991b6f6a50001d6bc8040001b6f2010000000c80404c80db7f85c72036dfe00003daf2014c92036dfe179937ad4f48e64deb53d249937ad4f45e65b7b53d23996ded4f42664deb53d332480db7f8
noncomputable def c412tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x458016dc5267c001b6b639f0006dad0008001b6b579975bd6a58e65d6f5a9649f0006dad9265d6f5a957993dbd6a58e64f6f5a964993dbd6a55e646dbda963991b6f6a52664f6f5a9499975bd6a5
noncomputable def c412tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 659574683301) c412tlrl c412tlrr
noncomputable def c412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 659661182196) c412tll c412tlr
noncomputable def c412trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1715f5bd6e50009d6f5b94045f5bd6e522e2f6f5b94045bdbd6e55c56f6f5b962b8bdbd6e58ae26dbdb940021b6f6e522e26dbdb9404c8015f494c920057d273248015f495c720057d240023dbd6e5
noncomputable def c412trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x237ad5be5c57d6f62d80026ded5be5c56f6f62d97159b6f8b60116f6f62d8045f5bd8b68ae20002c68002000058e22e20002c693e580003028ae3d6f5b940458000302cf960000c080459b6f8b6
noncomputable def c412trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599405614821) c412trll c412trlr
noncomputable def c412trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22bc9b6f937cc926dbe4dc8bc9b6f9378ae2deb57da2b8eded5f622e2deb57d93249b6f9375c56001a3ba39f00005d60116001a3ba49f00005d622e2036d6fa2b880db5be267c00017588b8eded5f6
noncomputable def c412trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x171c801696fcc92001a5bc04c801696f5c73d6f64dc8bcf5bd9378af3d6f64dd324800696fcc93d6f64dd71cbdbd9374c93d6f64dc8bcbdbd937cc92f6f64dc04cbdbd9378af2f6f64dc04cf5bd937
noncomputable def c412trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1315532691767) c412trrl c412trrr
noncomputable def c412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537769406) c412trl c412trr
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586319420869) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x75bd7b7a036c00b1b6f6f5bb7b40030000), (unpackWindows 19 3 5 0x11cf899f493e5c7315e48bc80998e64bcc899949328ae245c5715808bcc9299240020000), c412t⟩
theorem c412tlll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlll.values = true := by
  decide +kernel
theorem c412tllr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tllr.values = true := by
  decide +kernel
theorem c412tll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586377710788) c412tlll c412tllr (by decide +kernel) c412tlll_closed c412tllr_closed
theorem c412tlrl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlrl.values = true := by
  decide +kernel
theorem c412tlrr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlrr.values = true := by
  decide +kernel
theorem c412tlr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 659574683301) c412tlrl c412tlrr (by decide +kernel) c412tlrl_closed c412tlrr_closed
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 659661182196) c412tll c412tlr (by decide +kernel) c412tll_closed c412tlr_closed
theorem c412trll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trll.values = true := by
  decide +kernel
theorem c412trlr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trlr.values = true := by
  decide +kernel
theorem c412trl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599405614821) c412trll c412trlr (by decide +kernel) c412trll_closed c412trlr_closed
theorem c412trrl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trrl.values = true := by
  decide +kernel
theorem c412trrr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trrr.values = true := by
  decide +kernel
theorem c412trr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1315532691767) c412trrl c412trrr (by decide +kernel) c412trrl_closed c412trrr_closed
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537769406) c412trl c412trr (by decide +kernel) c412trl_closed c412trr_closed
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586319420869) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 106849597
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0f0c03e300bc0230f83c100f40fc00c00f00304c3d
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 234849597
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0f0c03e300bc0230f83c100f40fc00c00f00304c3d
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 426849597
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f40f3d0330403c1000f400fc033f000f0000c00f30033c000c1
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfe00f0c0f3e0fcf800fe3cf08003e0c008f0020cf08303e
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16189) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16189) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 490849597
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c30c0f800fe00f0830023c008003e000f400c100f0400fc000c000f003c04303d
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 554849597
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c30c0f800fe03c0830023c008003e000f400c100f0400fc000c000f003004303d
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 618849597
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0083c02030f43c3d0c00803c1000f400fc000c000f000304303d
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0300f0c00fe0000c0c030c0f80c3e0fc08ff02000f83c3e
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64514) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 2 3 2 0xc0), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64514) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 810849597
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303d0030403c1000f403fc000c000f0003f00ffc
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30c0f800fe00fccf0020cff43ffd0c008003e
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 1194849597
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc303e003f80fc23c00803c2000f8303d00f04003d03c040030003c000fc003043002
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 1258849597
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0ff30c0f8f002000f800fe0c0f403c1000f400fc000c000f0003043002
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 106873497
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c0c3c30f03e300803e300c03dc304cc1c0f0030c0c003c030703d
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 426873217
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e030cf02330803e00f433d00c03300304c02
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 746873237
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c13307c0c00c303030300c1
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf03ec0f4c0200f80f3
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 8490873217
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf00f8f02330833e3cf4c3d0cf40c100c033000f4c02
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 8554873217
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c020cf4f3d300803d00c03300304c3d
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cf8f3e03cc03efc08cc2f308c3e
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 2218873217
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f7cc100f70c100c30300304cc1
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf3303f0f300fb03e03cccf3
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 6186873217
noncomputable def c428tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x89c8010ab50000000c80400055632010008001aa953cb0013db8000000006000001aab180226c004f6e39cb0013db8
noncomputable def c428tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x800012380448000302e2720000c093c48006ae5227809ef9653ce027be59e73809ef9679c48006ae5
noncomputable def c428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18390433369) c428tll c428tlr
noncomputable def c428trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd55932278004d3b93ce00134eee738004d3bb9c48000cce4e5a000206804480d5cae4f12000333889c80066d6
noncomputable def c428trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1120856d9f9cb0006757226c0041d5d36700009c322780356c9d3ce00d5b27e7380356c9d3cb0006757
noncomputable def c428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3944659028379) c428trl c428trr
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 564835470) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6a801300206aac0030000), (unpackWindows 12 3 5 0xe7389e7089e1139e72c9e5889b73894f1202240020000), c428t⟩
theorem c428tll_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tll.values = true := by
  decide +kernel
theorem c428tlr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tlr.values = true := by
  decide +kernel
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18390433369) c428tll c428tlr (by decide +kernel) c428tll_closed c428tlr_closed
theorem c428trl_closed : every (GhostNGram.checkLocal c428M c428S 2) c428trl.values = true := by
  decide +kernel
theorem c428trr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428trr.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3944659028379) c428trl c428trr (by decide +kernel) c428trl_closed c428trr_closed
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 2) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 564835470) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 10026873217
noncomputable def c429tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00f4c3df0f40c100c03f00c043c1
noncomputable def c429tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3080c23308f02fcf4c02f00bf02
noncomputable def c429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c429tll c429tlr
noncomputable def c429trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf8c3e3f0bfc200fbc3e
noncomputable def c429trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333fffef3f83fe3ff80f3
noncomputable def c429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c429trl c429trr
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429tll_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tll.values = true := by
  decide +kernel
theorem c429tlr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tlr.values = true := by
  decide +kernel
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c429tll c429tlr (by decide +kernel) c429tll_closed c429tlr_closed
theorem c429trl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429trl.values = true := by
  decide +kernel
theorem c429trr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429trr.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c429trl c429trr (by decide +kernel) c429trl_closed c429trr_closed
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 11306873217
noncomputable def c430tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00f4c3df0f40c100c03f000043c1
noncomputable def c430tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3308f02fc0bc02fcf40023008302
noncomputable def c430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c430tll c430tlr
noncomputable def c430trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf8c3e3f0bfc200fbc3e
noncomputable def c430trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333fffef3f83fe3ff80f3
noncomputable def c430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c430trl c430trr
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c430t⟩
theorem c430tll_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tll.values = true := by
  decide +kernel
theorem c430tlr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tlr.values = true := by
  decide +kernel
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c430tll c430tlr (by decide +kernel) c430tll_closed c430tlr_closed
theorem c430trl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430trl.values = true := by
  decide +kernel
theorem c430trr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430trr.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c430trl c430trr (by decide +kernel) c430trl_closed c430trr_closed
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 12586873217
noncomputable def c431tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d03043c100c00f00fc003d
noncomputable def c431tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8fc2ff0803efc08cc2300bc023c0bcc2
noncomputable def c431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c431tll c431tlr
noncomputable def c431trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c431trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff0f033cccff03c30f03cc00f303cf0f
noncomputable def c431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c431trl c431trr
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431tll_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tll.values = true := by
  decide +kernel
theorem c431tlr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tlr.values = true := by
  decide +kernel
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c431tll c431tlr (by decide +kernel) c431tll_closed c431tlr_closed
theorem c431trl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431trl.values = true := by
  decide +kernel
theorem c431trr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431trr.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c431trl c431trr (by decide +kernel) c431trl_closed c431trr_closed
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 16426873217
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fbc3d300bc020f0403d00c03f00304c3d
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0f303fccff0ff8ffe03f8cfef3fbffe
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 17706873217
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fbc3d300bc020f0403d00c03f00304c3d
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0f303fccff0ff8ffe03f8cfef3fbffe
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 22826873217
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c3e3008ffdfff7c02f0f403d30f40c100c03f00f043fd
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff03ccffefffbcfe03f8cfe0ff83f3
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 24106873217
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3083c2f0f4c02f0083c100f430100c03f00304c3d
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffff80f303ffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 25386873217
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e03f803e300bc0230f803d30f40c100c03f00f07c3d
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc0f30fccffef3f83fefff80ff
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 8810873217
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00833d3cf4c020f0403d00c03300304c3d
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3e03f80f300f8c3efc08cc2f30833e
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 3307089217
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f000cc000f000f830020c308033e0033400c1033040330000c03030000040002
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 3627057217
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd03373c1c3043c13f04001c0070f000c00f033c00c1
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300f303f033c3f8033003c03e30f8c02cf34002f0080fe
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 3627065217
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f043cdc3043c1cf04001c0070f000c00f033c00c1
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03cc0f00cf033003cc3e03fbc020008c0200fb0fe
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 3627073217
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd0f373c1c3043c13f04001c0070f000c00f033c00c1
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f033c00f00cf033c03cc3e03fbc020008c0200fb0fe
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 3627089217
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xb00020330403c100f3400013000400f0000c00f300c3c000c1
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f03c3c0033300cc000f0c0f80f3e3c00833c2000f800fe
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 3627097217
noncomputable def c443tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1466ee89404b0000819000866ee89400037745110000000c80400039a3201000066ed4440a4edcddd8b4120337760044edcddd80112033776000000001800001b73460000200cddd802920337762d04edcddd8
noncomputable def c443tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9680000302826ce6ee1240448000302826c66ee12609b0000849226c66ee12489b39bb849826cddd150489b3774541526cddd150536839bba250008e6ee89400539bba250000ddd14a549b0000849
noncomputable def c443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1333614328357) c443tll c443tlr
noncomputable def c443trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4d94e6edd4936519bb7520014e6edd4a09cb9bb93a827266ee4e889cb9bb93a001466edd4ad04b76ecb6b412001b2d8044b76ecb682720002468002000048e0009b73523949c800091a0292001b2d889c99bb93a
noncomputable def c443trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d04b772b67b412004ad9c044b772b67826c0019b0c89b00066c3526c0019b0c0a48012b67826cddb9aac89b376e6ab526cddb9aac0020006b274da003353b93686dcd4ee0000ddb9aac04b00066c3
noncomputable def c443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1343018222) c443trl c443trr
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1333587346178) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xe6eccddb76edb9a03340030000), (unpackWindows 11 3 5 0x104d949b1136012c9b400055a09029202240020000), c443t⟩
theorem c443tll_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tll.values = true := by
  decide +kernel
theorem c443tlr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tlr.values = true := by
  decide +kernel
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1333614328357) c443tll c443tlr (by decide +kernel) c443tll_closed c443tlr_closed
theorem c443trl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443trl.values = true := by
  decide +kernel
theorem c443trr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443trr.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1343018222) c443trl c443trr (by decide +kernel) c443trl_closed c443trr_closed
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1333587346178) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 3627105217
noncomputable def c444tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x68fd8440c5fe51fe80000000c804000392320101160347fa00c580d1fe80000000060000061c918000080347fa0045fe51fe8
noncomputable def c444tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17aa000030222f51fe2964045800030226a80000c080064a3fc2d000868ff0b40061a3fc2d000928ff0b58bd0000a59
noncomputable def c444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20669532697) c444tll c444tlr
noncomputable def c444trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17aa4a3f96222fb1fe2ce80c58006ec65ea868fe588045ff0eea60009872563800047f871262fa0002c6800047f8732
noncomputable def c444trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x45ff16d7722f51fca34d8bd47f28d30316005b5dc8bd00068d30001fc3920c0020006d2f0134001a34d8bd00068d3
noncomputable def c444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1611470334) c444trl c444trr
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872334) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x251f9a3f8ff11fcbf2880d1fe1d87240030000), (unpackWindows 8 3 5 0x62f445e804d000c0316022c0020000), c444t⟩
theorem c444tll_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tll.values = true := by
  decide +kernel
theorem c444tlr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tlr.values = true := by
  decide +kernel
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20669532697) c444tll c444tlr (by decide +kernel) c444tll_closed c444tlr_closed
theorem c444trl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444trl.values = true := by
  decide +kernel
theorem c444trr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444trr.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1611470334) c444trl c444trr (by decide +kernel) c444trl_closed c444trr_closed
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 2) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872334) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 3627113217
noncomputable def c445tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12c000206400219bba250001468c806d04ee8ddd80000000c80400019bb5110113ba377600a480cddd8b412033776000200cddd8000000006000006e8d180011203377600a4ee8ddd8
noncomputable def c445tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x96800003024da00000c0a09b0000849826d46ee0e549b000084901120000c0889b19bb839826c66ee0e400551bba254da066ee89400251bba254da146ee89489b51bb839
noncomputable def c445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1369160229) c445tll c445tlr
noncomputable def c445trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4da003353b93686e8d4ee827346edd4a09c99bb752227346edd4800500cd4eeb412ddd32dad048006cb60112ddd32da09c800091a0009ba3523949c800091a0292001b2d889c99bb752
noncomputable def c445trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa48012b67b412004ad9c044b76eb67526cddd1b0e09b37746c3b412ddbad9d49b00066c3826c0019b0c04b00066c30008001ac9c00037746ab226c0019b0c89b37746c3
noncomputable def c445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58148499) c445trl c445trr
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x146eccddb774dd1a03340030000), (unpackWindows 11 3 5 0x104d949b1136012c9b400055a09029202240020000), c445t⟩
theorem c445tll_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tll.values = true := by
  decide +kernel
theorem c445tlr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tlr.values = true := by
  decide +kernel
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1369160229) c445tll c445tlr (by decide +kernel) c445tll_closed c445tlr_closed
theorem c445trl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445trl.values = true := by
  decide +kernel
theorem c445trr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445trr.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58148499) c445trl c445trr (by decide +kernel) c445trl_closed c445trr_closed
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 3627145217
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff4fc10f073c1ff040c1000700133c003003c30f0f3c30c1
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f00f303f033f3f8033003f0fef0f80fe00f8002300bc0230f8cfe
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 3627177217
noncomputable def c447tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c100070010304cf000c00f0c3c3cf0
noncomputable def c447tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x8ffdfff43fdcf04fc1ff073fd
noncomputable def c447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c447tll c447tlr
noncomputable def c447trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec3f8cfef3fbc3ef00803e30f80fe
noncomputable def c447trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f00f303f0333ffbffe00cc00f
noncomputable def c447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c447trl c447trr
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c447t⟩
theorem c447tll_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tll.values = true := by
  decide +kernel
theorem c447tlr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tlr.values = true := by
  decide +kernel
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c447tll c447tlr (by decide +kernel) c447tll_closed c447tlr_closed
theorem c447trl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trl.values = true := by
  decide +kernel
theorem c447trr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trr.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c447trl c447trr (by decide +kernel) c447trl_closed c447trr_closed
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 3627185217
noncomputable def c448tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x41918592d00030646164b4000019184c11000000003100400003890c4010047000005064030b006461705132c019185c00004006461700000000000c00000064e243000042c019185c1b4cb00646170
noncomputable def c448tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xc2df0000161a4cb7c00005868000464e24b0e2dc5000001808000400000b0e000011859384842dc461654590042c00001808c2dc0000145951b4c646164b5b6d31918592d4cb7000005164471400000602
noncomputable def c448tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 498160792787245) c448tll c448tlr
noncomputable def c448trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x146db191853666db6c64614d98b7141918536651b6d18596d39b6db46165b4e7146c64614d99b4cb00019f462dc5118596d38030b00019f4600001185938c842df4616563a5132c00067d19c51b46165b4e
noncomputable def c448trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1b4cb00059c7f0042e165671fc030b00059c7f30b700006454d32dc000191535132c001671fc000400019c2f004700006454db6d300644b867144c01912e1946d300644b8600002164e240c42dc00019153
noncomputable def c448tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 51546180486) c448trl c448trr
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1148997312294) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x6461461640191859399389000180000), (unpackWindows 18 3 6 0x4cb70c2dc10b70011c6db6d46db7146cb7146db4d46d37144c000c6d32d44cb00c2c010b000100000), c448t⟩
theorem c448tll_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tll.values = true := by
  decide +kernel
theorem c448tlr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tlr.values = true := by
  decide +kernel
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 498160792787245) c448tll c448tlr (by decide +kernel) c448tll_closed c448tlr_closed
theorem c448trl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448trl.values = true := by
  decide +kernel
theorem c448trr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448trr.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 51546180486) c448trl c448trr (by decide +kernel) c448trl_closed c448trr_closed
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1148997312294) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 4587089217
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x230080c103343cd3cc0cf000c0c300cc0ff0
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3c33e00cc3330f08fc23c080c2330803e
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 4907041237
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0083c100080cc00c00f000300c1
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc33003c0fef00803e30f8033
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 4907041277
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cc33003c0fe00f8c3e00ccc02000b002030403003c00cc0f07c02
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 4907041297
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cc33003c0fe00f8c3e00ccc02000b002030403003c00cc0f07c02
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 4907041337
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc23c0bf020c08c02f00b30200080c10f040f000c03300333002
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f303c30f3cccc330ccc00f03f833e3cf803e330bcc230f8033
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 4907041357
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc23c0bf020c08c02f00b30200080c10f040cc00c00f00c07002
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f303c30f3cccc330ccc00f03f833e3cf803e330bcc230f8033
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 4907041377
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c2fc080c2cc0bc020c08f02c0083c100080cc00c00f00304c02
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf0f003c3333cccc0f00ccf3e03f8c3ef30803e0cf8c33
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 4907041397
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c2fc080c2cc0bc020c08f02c0083c100080cc00c00f00304c02
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf0f003c3333cccc0f00ccf3e03f8c3ef30803e0cf8c33
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 4907041477
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cc33003c0fe00f8c3e00ccc02000b002030403003c00fc0f07c02
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 4907041497
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cc33003c0fe00f8c3e00ccc02000b002030403003c00fc0f07c02
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 4907041537
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c02c008c020f07ffc03040020ff0cfcf3f03f000c00f003f0ffc
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0cc03330cc00f3ffbcfe0ff80fe30fbc3e33fbffe
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 4907041557
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cc33003c0fe00f8c3e00ccc02000b002030403003c00fc0f07c02
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 4907041577
noncomputable def c461tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f0083c1000b00233f3cfc00c00f003f00c1
noncomputable def c461tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc2ff0bcc20f0b3c2030b0c2cc08f02fc08cc2
noncomputable def c461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c461tll c461tlr
noncomputable def c461trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefff8cfef3f83fe3cfbf3e30fbc3e0cf80fe
noncomputable def c461trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f3ccff3330cfc330ccc00f
noncomputable def c461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c461trl c461trr
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c461t⟩
theorem c461tll_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tll.values = true := by
  decide +kernel
theorem c461tlr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tlr.values = true := by
  decide +kernel
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c461tll c461tlr (by decide +kernel) c461tll_closed c461tlr_closed
theorem c461trl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461trl.values = true := by
  decide +kernel
theorem c461trr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461trr.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c461trl c461trr (by decide +kernel) c461trl_closed c461trr_closed
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 4907041597
noncomputable def c462tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28bb82199acbaee08666b28ba02199acbae808666b089b82199ac0008086669000266799a400000000600000666f18000000865a4089a02199ac
noncomputable def c462tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2000048e000999bd2380004de320100010cb48040448000302a2ef99e66b2ebbe6799aca2e999e66b2eba66799ac226f99e66b00000003201
noncomputable def c462tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591202326956) c462tlll c462tllr
noncomputable def c462tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x89a02195cea2e8086573889b8000842a2ee000210aebb80008422268000210a8ba0000842000808652d8044c333bbe01133cceefaeba0000842
noncomputable def c462tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1120042f9889be6795cea2ef99e573aebbe6795ce226999e573a8ba66795ce226e086573a8bb82195cebaee086573aeba66795ce
noncomputable def c462tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3211027125710) c462tlrl c462tlrr
noncomputable def c462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19864225818) c462tll c462tlr
noncomputable def c462trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1375cf33be65dd73ccef99775c333be64d173ccef99745cf33be64d170ccef99745c333be65d160042f993758010be65dd60042f99375c333be6
noncomputable def c462trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d170ccf34d3758010cd35dd6004334c044c333cd30112004334d3458010cd300013ccde4c0020006a270008004334d7458010cd3
noncomputable def c462trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70465427) c462trll c462trlr
noncomputable def c462trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17458010a5f4dd6004297d775cf33cd30112004297d3458010a5f4d173ccf34d745cf33cd34dd70ccf34d775c333cd301133ccf34d375cf33cd3
noncomputable def c462trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5dd73cce97d345cf33a5f5d173cce97d375cf33a5f4dd70cce97d775c333a5f01130cce97d345c333a5f5d170cce97c044cf33a5f
noncomputable def c462trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612089199199) c462trrl c462trrr
noncomputable def c462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599274695891) c462trl c462trr
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1324326390758) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x199e410ccf33866600433378000), (unpackWindows 13 3 5 0x5d77a2ee44deeba51742268bbad375ae8b4d1602240020000), c462t⟩
theorem c462tlll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlll.values = true := by
  decide +kernel
theorem c462tllr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tllr.values = true := by
  decide +kernel
theorem c462tll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591202326956) c462tlll c462tllr (by decide +kernel) c462tlll_closed c462tllr_closed
theorem c462tlrl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlrl.values = true := by
  decide +kernel
theorem c462tlrr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlrr.values = true := by
  decide +kernel
theorem c462tlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3211027125710) c462tlrl c462tlrr (by decide +kernel) c462tlrl_closed c462tlrr_closed
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19864225818) c462tll c462tlr (by decide +kernel) c462tll_closed c462tlr_closed
theorem c462trll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trll.values = true := by
  decide +kernel
theorem c462trlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trlr.values = true := by
  decide +kernel
theorem c462trl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70465427) c462trll c462trlr (by decide +kernel) c462trll_closed c462trlr_closed
theorem c462trrl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trrl.values = true := by
  decide +kernel
theorem c462trrr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trrr.values = true := by
  decide +kernel
theorem c462trr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612089199199) c462trrl c462trrr (by decide +kernel) c462trrl_closed c462trrr_closed
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599274695891) c462trl c462trr (by decide +kernel) c462trl_closed c462trr_closed
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1324326390758) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 5867177217
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008fc103f70fdc3043c100c0c3003073c1
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc0cc00fc03f0fe00f8c3e03f8033
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 6187057217
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0f0400d033400100c00f033c00c1
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00cf033003cc3e300bc0200f80fe
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 6187097217
noncomputable def c465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d0f04301030400dffc03f03fc0cf000c00f0f3c0001
noncomputable def c465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330bcc2fc083023c080c2300bfcd00083cd3c37f0d3f37c02
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c465tll c465tlr
noncomputable def c465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbffef3f80fe33f83fe3cfbc3e0cf803e3f0bfc230fbf3e
noncomputable def c465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f003cc0f0c3f0f30fcf333c0cc33303cf3f3
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c465t⟩
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tll.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tlr.values = true := by
  decide +kernel
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trl.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trr.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 6187105217
noncomputable def c466tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f37ff003043c1f3c03f000c00f033c0ff0
noncomputable def c466tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fbcc23f0bfc23c0bf02300bc020c08cc2
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c466tll c466tlr
noncomputable def c466trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cc3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c466trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f0fcf3f3cccc0f3c3cc00f
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c466t⟩
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tll.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tlr.values = true := by
  decide +kernel
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466trl.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466trr.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 6187113217
noncomputable def c467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f37ff003043c1f3c03f000c00f033c0ff0
noncomputable def c467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8fc2ff0803efc08cc2300bc023c0bcc2
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c467tll c467tlr
noncomputable def c467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30330cccffefff803333fbcfe3cfbf3e03f83fe
noncomputable def c467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0fcfcc00f03cf0f30fccc0f
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c467t⟩
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tll.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tlr.values = true := by
  decide +kernel
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trl.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trr.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 6187185217
noncomputable def c468tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7ff003043c1f3c03f000c00f033c0ff0
noncomputable def c468tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30f83c23f0bfc2fc08cc2300bc023c0bcc2
noncomputable def c468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c468tll c468tlr
noncomputable def c468trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cc3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c468trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f0fcf3f3cccc0f3c3cc00f
noncomputable def c468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c468trl c468trr
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c468t⟩
theorem c468tll_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tll.values = true := by
  decide +kernel
theorem c468tlr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tlr.values = true := by
  decide +kernel
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c468tll c468tlr (by decide +kernel) c468tll_closed c468tlr_closed
theorem c468trl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468trl.values = true := by
  decide +kernel
theorem c468trr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468trr.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c468trl c468trr (by decide +kernel) c468trl_closed c468trr_closed
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
