import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part078
noncomputable def c389M : Machine 4 := unpackMachine4 21797359247
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4651281000e00224d5ab6ca32a4400000008a04000225128101da044a911ab68112a440000000040007680004086ada0001080076ca32a44
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xeda22517c95b688945f256d5c6519353b680021f256da00087c95b5689464d4003c6519355b5600224d4003a2519353b5689464d4ed5c651935
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019383679285) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16d5a2516be3b571945af8ed580086be5b560021af8ed5a2516be000e0009a58003a2516965b691945f24000004538200012894e08003c651696
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6adb28ca2bc07681128af6ada044a2bc076ca328af6adb28bd748000011289f01da043d749ab6810f5d201db28bd7480004a3289f
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569213191870) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020665337801) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x128c8089465144a200200010000), (unpackWindows 6 3 5 0x1ab680ed5b5676ac0038000), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019383679285) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569213191870) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020665337801) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 21797359267
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x59ce0000e08003800893539ce0000e08000000228100000000400076800040801da044a9100002251281
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x44a27db4780005a23b680021f280038002696a3d60000e08000004538200012894e08003a251696
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2109768467330) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x11244a200200010000), (unpackWindows 9 3 5 0x1db46d1e03b68f5bd6759ce739c0038000), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2109768467330) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 21797359327
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe00fc3f230340f230fbc0c00c400c0003c0030300f1
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 21797359347
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe00fc0f20fc8c3e00c40f10003c00f030c0d
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 21797359367
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe00fc0f20fc8c3e00c40f10003c00f030c0d
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 21797359447
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3c3fbf0fe0c0f800f200fc830fe003c40031fc0c4f03c00000f000fc0f0300d
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 21797359467
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f8003f003c803f20c0f800f10c034f03c00000f000000c7f032
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 2) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 21797359527
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f03c0ff03f000003c00f303c3c
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff803f30f8f3e33f8f0d03c80f100c433130343f2
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 21797359547
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dfcf003103c7cc00003c00fc03c3c
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccfe00fcc3e33340f20fc8f3e
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 21797359567
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe00fc0f20fc8c3e00c40f10003c00f0f0c0d
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 23077359207
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f03c8c3e00c4000f000c0d
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 24485359207
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3e000c0c30034c0d0003c0000c40f2
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 24549359207
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc00030030c003efc0c800f20c0f830320c0340032000c400000c000f00000034f032
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 24741359207
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300fcc3e3c340f23cfbcc000c43000003c00fc00c0d
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 24805359207
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300fcc3e3c340f23cf80310cc7f000003c00f300c0d
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 25125359207
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e03ccc0d0003c0000c40f2
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 25189359207
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e03ccc0d0003c0000c40f2
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 25381359207
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3cf80f303c8c0d3c34c3e00c43c0ff03f000003c00f300331
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 9573399207
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303cc3e300fc0300f4c3d0003c0000c40f2
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 22373399207
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8c3ef00cc3d0003c0000c40fd
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 10213399207
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d03c833130f433df303fc00003c00fc00031
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fff3333c3cf33cfcf33cfbc33fcccff3
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 23013399207
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03c8c3ef0ccc3d0003c0000c43fd
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 1317415287
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f230f80310003c000330c3d
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 2597415287
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f230f80310003c000330c3d
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 3877415287
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4031c0c4c3dc330ccc0003c000333ccc
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc3ef0f800fc3c8cf230cbc3203cbcf2
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 7717415287
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f230f80310003c000330c3d
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 8997415287
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f230f80310003c000330c3d
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 10277415287
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f30f800ff0c803230c80f230f7ccc00c40cc0003c003333c3d
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 14117415287
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4cc0f3000cc3c03f000000c00f0000c0
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30f8f3e00fcf3d00f4c3d0cf40f2
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 16677415287
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4031c0c4c3dc330ccc0003c000333ccc
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30fbc3e00fccf2f0c80f2c3cbcf2
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 20517415287
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf803f03c8c3d3cf4c3e00c7cc00333f000003c000300331
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 23077415287
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f230f80310003c000330c3d
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 101415387
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf830303c8c3d3cf4c3e00c7cc00333f000003c000300331
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 229415387
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f230f80310003c000330c3d
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 421415387
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf83033cf40f230f80cc00c7f000003c00f300c3d
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 485415387
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf83033cf40f230f80cc00c7f000003c00f300c3d
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 613415387
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0cc3e3cf40f23cf80cc00c7f000003c00f300c3d
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 741415387
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc3e3cf8f3d30f433d03c8031f3000cc0300000f003f003300331
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 1061415387
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf833303c8c3d3cf4c3e00c7cc00333f000003c000300331
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 1189415387
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf83333cf40f230f80cc00c7f000003c00f300c3d
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 1253415387
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f330f8f3d03c8f3e00c7fc00333f000003c00f300c3d
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 2597415487
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc3e303fcf203c8cf230f8c3d00c703133f0000f0000fcf3f3c3d
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 3877415487
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4031c0c4c3dc3f0cfc0003c0003f3cfc
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3ef0f8c0fc3c8cf230cbc3203cbcf2
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 8997415487
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cf3e303c0f230f4f3d30f833103f00310300000f003f00f30003d
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 10277415487
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310303cc003f0f000000c00f003f00
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f30f8f3e303c0f200f4c3d3cf403e
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 14117415487
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f230f80310003c0003f0c3d
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 16677415487
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc0f2f0f7c3230fbcfc00c40fc0003c0033f0c3d
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 20517415487
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f230f80310003c0003f0c3d
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 21797415487
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7fc003f3cc00003c00fc003c0
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf3e30fc0f230f4f3d03f4c3e
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 101415587
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f230f80310003c0003f0c3d
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 165415587
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7fc003f3cc00003c00fc003c0
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3e3cf83fd30f4f3d03f40f2
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 421415587
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83c303c8c3d3cf4c3e03f3cc0ff003000003c00fc00031
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 485415587
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83c303c8c3d3cf4c3e00c7fc003f3f000003c00f300331
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 613415587
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3000c30330f8f3d03c8f3e00c7fc003f3f000003c00f300c3d
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 805415587
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0fcccfd3ff40f20ff00310003c0003f0c3d
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 1061415587
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f330f8f3e3cf433130f40f203f03c0ff03f000003c00f300031
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 1253415587
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f230f80310003c0003f0c3d
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 1317423287
noncomputable def c446tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ba00455d30076811574c6ada0455d320b6811574c82da0001081ae800004200000000040007680004086ada00010820e80000420
noncomputable def c446tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x159d667400022b328100013acca04000011599d6ba159d5d320e8567574c01db59d5d31ab6d67574c82db59d5d300000002281
noncomputable def c446tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2261301417804) c446tlll c446tllr
noncomputable def c446tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe0022ad60b6d6759ad6ba159d66b60e856759ad83a004566b4076d6759ad6ada04566b60b681159ad6ba004566b5ab6d6759ad
noncomputable def c446tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16d5ceb3ab574168acead4003ceb3ab53b573acead4ed5a2b3ab55b560022ad5d058008ab5000e8acead56d5a2b3ab5
noncomputable def c446tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019383679669) c446tlrl c446tlrr
noncomputable def c446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31810738605) c446tll c446tlr
noncomputable def c446trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x114e08ed74eb3bc15b5d3acef05d074eb3bc13b5c8acef056d722b3bc13b5c0022f056d70008bc1741c0022f05d0722b3bc1
noncomputable def c446trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6adb59dd6e9ae801175ba83a0045d6e8076d6775ba01da045d6e9ab681175ba000e0009a58003a2b3696000f3acda5a0b681175ba
noncomputable def c446trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90592130) c446trll c446trlr
noncomputable def c446trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b573acdb796d5a2b36de74168acdb78ed5ceb36de5b560021b79d0580086de6ba159dd6ea0e856775ba3b560021b78ed5a2b36de
noncomputable def c446trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d074eb3857741c8ace15ced74eb38575b5d3ace15ced722b38573b5c002215d6d70008857741c002215d6d722b3857
noncomputable def c446trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1994423744222) c446trrl c446trrr
noncomputable def c446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248103392698) c446trl c446trr
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1994423745205) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x159d408aceb3456600200010000), (unpackWindows 13 3 5 0x41d06ba0e8396d71dae82dad5b4076ba0b5b5676ac0038000), c446t⟩
theorem c446tlll_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tlll.values = true := by
  decide +kernel
theorem c446tllr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tllr.values = true := by
  decide +kernel
theorem c446tll_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2261301417804) c446tlll c446tllr (by decide +kernel) c446tlll_closed c446tllr_closed
theorem c446tlrl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tlrl.values = true := by
  decide +kernel
theorem c446tlrr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tlrr.values = true := by
  decide +kernel
theorem c446tlr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019383679669) c446tlrl c446tlrr (by decide +kernel) c446tlrl_closed c446tlrr_closed
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31810738605) c446tll c446tlr (by decide +kernel) c446tll_closed c446tlr_closed
theorem c446trll_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trll.values = true := by
  decide +kernel
theorem c446trlr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trlr.values = true := by
  decide +kernel
theorem c446trl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90592130) c446trll c446trlr (by decide +kernel) c446trll_closed c446trlr_closed
theorem c446trrl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trrl.values = true := by
  decide +kernel
theorem c446trrr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trrr.values = true := by
  decide +kernel
theorem c446trr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1994423744222) c446trrl c446trrr (by decide +kernel) c446trrl_closed c446trrr_closed
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248103392698) c446trl c446trr (by decide +kernel) c446trl_closed c446trr_closed
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1994423745205) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 3877423287
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x39ce0000e08000011599d000e0022ad4000000228100000000400076800040801da0455d3000022b3281
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b5c002215c003a2b36966ba00001688000566538282ce0000e09d05800038200000114e080038002696
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1542832784258) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x115456600200010000), (unpackWindows 9 3 5 0x35d03b5c03b5d05c16759ce739c0038000), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1542832784258) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 7717423287
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffbc00f003c80ff20c0f803f10c0f4f0cc00000f000000c400fd
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 10277423287
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffbc00f03fcbf032003c8303e003f403f10c0f4f0cc00000f000000c4f032
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 14117423287
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03f0c0f833fe003c8303d003f40ff200fc400313c3c4f0000000330003c333c03d
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 16677423287
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfdf03f4303d3cfc7f3f1cc0f7f3cc000c4f0cc00000f0003cf3003f1
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03ff03fcfffe0fffb3ffeffff8303ecc0f800f23c0cbf03203fc833fe
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 20517423287
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303d3f330003100fc4fcc000000f0003c300f0cc
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cfc33fef00fc0ff2003f40cfd003c8303e
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 21797423287
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fef00fc0ff2003f400f20c0f8f0f100fc4f0cc00000f000000c4303d
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 23077423287
noncomputable def c454tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22b328100013acca06ebbd67574c01db59d5d31abbd67574c00000008a04076811574c6aee0455d31abb8000420000000004000768000408baee0001082ebb811574c
noncomputable def c454tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b560022b757758008add000e0022ad4003a2b3ab5000f3acead4076d6759ad6aef59d66b5abb81159ad000159d667407681159adbaee04566b6ebbd6759ad
noncomputable def c454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1137053) c454tll c454tlr
noncomputable def c454trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x76d6715ba6aef59c56e9abb81115ba000f3acda5807681115babaee04456e80005665382000e0009a59775ceb3add5dd68aceb74ed5ceb3add00000114e08003a2b3696
noncomputable def c454trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b5d3ace35d7774eb38d75ddc002235ced722b38d75ddc8ace35ced5ceb3bc65dd73acef18ed5a2b3bc63b560022f197758008bc65dd68acef18ed700088d7
noncomputable def c454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3211518219706) c454trl c454trr
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019420031709) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x159d408aceb3456600200010000), (unpackWindows 7 3 5 0x175ddabb80ed5dd676ac0038000), c454t⟩
theorem c454tll_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tll.values = true := by
  decide +kernel
theorem c454tlr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tlr.values = true := by
  decide +kernel
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1137053) c454tll c454tlr (by decide +kernel) c454tll_closed c454tlr_closed
theorem c454trl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trl.values = true := by
  decide +kernel
theorem c454trr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trr.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3211518219706) c454trl c454trr (by decide +kernel) c454trl_closed c454trr_closed
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019420031709) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 2597423487
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f1fc3c400313fff3fffcf00c7f0fc3cff3f00000000f0003c3f3f3fc
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fd3c3f400fd3c0f7f03df03f7fff1f00f40ff13cfc7f3f13ffc4303d
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f2fc3cbfffd0fff4fffd003cbf3fd03ff433fd00ff7c3fd3cff7cffd
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf3fffcfffffbf00ffc33ff3fe0fff833fe0c0fbf03e3cff8fffe
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 3877423487
noncomputable def c456tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f13cff3f3fc000c4f0fc0000330003c003f0fc
noncomputable def c456tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f7303d003f7c03d00fc4f3f1fcfc4303d
noncomputable def c456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c456tll c456tlr
noncomputable def c456trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffbc03e0c0f800f2cc0c8f032fc0c80ff2
noncomputable def c456trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33ffffefc03f3ffe3cffbf3fe0fff8fffe
noncomputable def c456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209918) c456trl c456trr
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c456t⟩
theorem c456tll_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tll.values = true := by
  decide +kernel
theorem c456tlr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tlr.values = true := by
  decide +kernel
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c456tll c456tlr (by decide +kernel) c456tll_closed c456tlr_closed
theorem c456trl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trl.values = true := by
  decide +kernel
theorem c456trr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trr.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209918) c456trl c456trr (by decide +kernel) c456trl_closed c456trr_closed
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 8997423487
noncomputable def c457tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffc3c3f0fcfc3cff0f30000000f0003f000ff00
noncomputable def c457tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf4fc3d3ccf4f03d00fc40ff10c0f43c3d
noncomputable def c457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c457tll c457tlr
noncomputable def c457trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff8303e0f0f800f20c3f43cfd00ff40ff2
noncomputable def c457trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3ffccffcf3fff0ffc03ffc0ffcc3ff0cf
noncomputable def c457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c457trl c457trr
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c457t⟩
theorem c457tll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tll.values = true := by
  decide +kernel
theorem c457tlr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlr.values = true := by
  decide +kernel
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c457tll c457tlr (by decide +kernel) c457tll_closed c457tlr_closed
theorem c457trl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trl.values = true := by
  decide +kernel
theorem c457trr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trr.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c457trl c457trr (by decide +kernel) c457trl_closed c457trr_closed
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 10277423487
noncomputable def c458tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff303f3c03fc03ff00fc303fc003cc03f00000000f0003f003f300
noncomputable def c458tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3d3f0f40ff10c0f4f03d3fff000313c3f0fcfc3cff003f1
noncomputable def c458tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262080) c458tll c458tlr
noncomputable def c458trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3e3f0f80ff20c0f8f03e0f3f403fd3fcf400fd0c3f400f2
noncomputable def c458trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3cffff3fff0ffc33ffccffc03ffc0f3fcf833fe0fffbf30f
noncomputable def c458tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c458trl c458trr
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c458t⟩
theorem c458tll_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tll.values = true := by
  decide +kernel
theorem c458tlr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tlr.values = true := by
  decide +kernel
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262080) c458tll c458tlr (by decide +kernel) c458tll_closed c458tlr_closed
theorem c458trl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458trl.values = true := by
  decide +kernel
theorem c458trr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458trr.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c458trl c458trr (by decide +kernel) c458trl_closed c458trr_closed
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 14117423487
noncomputable def c459tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db75d5f31af8dd777ac8be375ddeb007681157cc8be20001081af881177ac0000000040007680004086be200010822f881177ac
noncomputable def c459tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1af881175bd000e8baead4003aeebab501da045d6f40005d7599d00008acca040002eb3281000004566740038008ab5
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c459tll c459tlr
noncomputable def c459trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x114e09f17a2ebbc53b5ebbaef15f17aeebbc53b5e0022f15f178008bc501db75dd6f5af8dd775bd8be375dd6f4ed7a2ebbc5
noncomputable def c459trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f17aeeb8df3b5ebbae35df1780088df7c5e8bae37ced780088d7000e0009a58003a2b3696000ebacda58ed7a2eb8d7
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90592130) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2403169564093) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x175dc08bdd75022abacd159aeeb45d600200010000), (unpackWindows 7 3 5 0x117c5af8be2f3b5e03b40038000), c459t⟩
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tll.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlr.values = true := by
  decide +kernel
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trl.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trr.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90592130) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 2) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2403169564093) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 16677423487
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fefc0fc0ff2fc0c800f20c0f803f10c0f4f0fc00000f000000c400fd
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 20517423487
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffbf03f003c80ff20c0f803f10c0f4f0fc00000f000000c400fd
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 21797423487
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f433fd03fc4303d003f4fffc000c4f0fc00000f0003cff003f1
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfffffff0fffbf03ffc3fc0ff20c0f8fffd03ff43ffd003c833fe
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 1061431287
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7fc03030f0c3303cc00003c00fc00fc0
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f330f8f3e0cf4f3d03c80fe
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 7717431387
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c8c3e03f80310003c003030c3d
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 20517431387
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf3e03f80f230f4f3d30f80313030f0c0300000f003f00f300331
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 7717431587
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80fe03c8c3d3cf4c3e3cf3cc030f03000003c00fc00031
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 20517431587
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3fc030f3cc00003c00fc003c0
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e03f80f20cc4c3d3cf4c3e
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 1317439227
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f230f80310003c000030c3d
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 1317439247
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f230f80310003c000030c3d
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 1317439267
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8c3df0f4032c0300310003c000033031
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff3c8c3e03cb0f233cbc3e
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 1317439327
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f230f80310003c000030c3d
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 1317439347
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f230f80310003c000030c3d
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 1317439367
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf03c8c32f0c8c3ef0f403130f400c0003c00c030032
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 1317439447
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d03cbc31c0c4c3130f4c3cf0f003c0003c00c0f0031
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3f80cfc33c0fec3f8c3e33cbcf2f0f8cfe
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 1317439467
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c3df0f4c32c0f00310003c0000f3031
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc3ec3c8cf2f3cbc3e
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 1317439527
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30f8f3e3cf433130f40f20cf3cc000f3f000003c000300031
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 1317439547
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fcfff0031f0f00fc0003c0000f3cfc
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccfe3ff80cf03c83f230f4cfd3ff4c3e
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 1317439567
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f230f80310003c0000f0c3d
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 2981439207
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80c303c833d3cf4c3e00f7cc000c43000003c00fc00c3d
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 3045439207
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80c303c833d3cf4c3e00f40310cc7f000003c00f300c3d
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 3109439207
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d0cf4c3df0f733d00f7cc000c7f000003c00330303d
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcc3030ccc3033c33e3cf8c3e03c8cf2f0fbf3e
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 3173439207
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c303030cf3e03c8c3e000c33d00f4c3df300000f003f0000c4f3d
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 3621439207
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7fc000c7cc00003c00fc003c0
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03cc0f230f433d3cf4c3e
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 4261439207
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4cc0f3000310c00f000000c00f003f00
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cf8f3e030c03e0cf4f3d03c8c3e
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 4325439207
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7cc000c43313c03f000000c00f000cc0
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cf8f3e030c03e0cf4f3d03c8c3e
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 4389439207
noncomputable def c486tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7cc000c70313c03f000000c00f000cc0
noncomputable def c486tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32fcf4332cccb33d30f7c3d0cf4f3d
noncomputable def c486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c486tll c486tlr
noncomputable def c486trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf8c3ef0f833ef3c803e03cb0f233cb03e
noncomputable def c486trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333ccc3fcf80c3c30fcc3
noncomputable def c486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c486trl c486trr
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c486t⟩
theorem c486tll_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tll.values = true := by
  decide +kernel
theorem c486tlr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tlr.values = true := by
  decide +kernel
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c486tll c486tlr (by decide +kernel) c486tll_closed c486tlr_closed
theorem c486trl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486trl.values = true := by
  decide +kernel
theorem c486trr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486trr.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c486trl c486trr (by decide +kernel) c486trl_closed c486trr_closed
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 4453439207
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc000c403d3c03f000000c00f000cc0
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0030c0c0c330f833e3cf40f200f8f3e
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 4901439207
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc000c7cc00f00fc03c03f000000c00f000cc0
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033cc3e0cf8f3e3cf40f200f4c3d0cf403e
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 5093439207
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0cf00f8c3e03cc03d30f7c000000c0000c40f2
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 5221439207
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8003003cc3d0003c0000c40f2
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 5541439207
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8003003cc3d0003c0000c40f2
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 5605439207
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8003003cc3d0003c0000c40f2
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 5669439207
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c8032c0c8c32c0c4c3d0003c0000c7c3d
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cff0f800333cbcf230f800f
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 6181439207
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7fc000c43310303cc00003c00fc003c0
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3f3003c30f00cc33303c8c3e3cf80f3
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 6309439207
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8033003cc3d0003c0000c40f2
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 7717439207
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80cf3cf40f230fbcc000c43000003c00fc00c3d
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 8997439207
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80cf3cf40f230f80310cc7f000003c00f300c3d
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 10405439207
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3d30f7c3d0cf7cc000c7f000003c00330003d
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3e030c0cff0f833e03c8cf230f8f3e
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 10469439207
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf4c3d00c403df0f7f003303c000000c003c03cc0
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0c33cfbf3e033cc3ef0f8cf20cc80f200f833e
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 10533439207
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33230cbc32fcf433d3cf403230f7cc000c7f000003c003303c3d
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf003ff3e030c30f0cf8c3ef0f8cf2fcc80f2f3c8f3e
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 10661439207
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3d30f7c3d0cf4cc0f3003000003c00fc00031
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3e030c0cff0f833e03c8cf230f8f3e
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 10725439207
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3d30f7c3d0cf7cc000c7f000003c003300331
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3e030c0cff0f833e03c8cf230f8f3e
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 10789439207
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf4c3df0f433d3303cc00003c00fc00031
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3e030c0cff0f833e03c8cf230f8f3e
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 10853439207
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf4332f0f433d3cf7cc000c7f000003c003300c3d
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf0c0c0c3033cf3efcfbc3e33c8c3e0cf8003
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 11045439207
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf4c3df0f433d3303cc00003c00fc00031
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3e03cc0cff0f833e03c8cf230f8f3e
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 11109439207
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf4c3df0f433d3303cc00003c00fc00031
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3e03cc0cff0f833e03c8cf230f8f3e
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 11173439207
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3df0f403d30f433df303f003303c000000c003c00031
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3c3c0f3303c0cf3cfbc3e0cf803e03c8cf230fbf3e
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 11301439207
noncomputable def c508tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcc0fc3003cc03f30030c000000f000fc000f0c0
noncomputable def c508tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33d3c0f4033d0ccf40f313cf03f3c0000c4303d
noncomputable def c508tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 960) c508tll c508tlr
noncomputable def c508trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33e0f3c8303e3c0f830f23fcf40332003c80cf2
noncomputable def c508trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c30cf0333c0cf33ccf83f3e3fcf800cf
noncomputable def c508tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c508trl c508trr
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16189) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c508t⟩
theorem c508tll_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tll.values = true := by
  decide +kernel
theorem c508tlr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tlr.values = true := by
  decide +kernel
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 960) c508tll c508tlr (by decide +kernel) c508tll_closed c508tlr_closed
theorem c508trl_closed : every (GhostNGram.checkLocal c508M c508S 2) c508trl.values = true := by
  decide +kernel
theorem c508trr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508trr.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c508trl c508trr (by decide +kernel) c508trl_closed c508trr_closed
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 2) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16189) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 11493439207
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33d00cc8f03d000c4303d00cf7f0c00f303f00000000f0000c303fcc0
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c3ccf00fcc0ff30033c033e3ccf8303e0c3c83cf23c0f80cf3
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 2) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 11621439207
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c0cf30f8f3d03c8f3e0cc7cc000c7f000003c000300c3d
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 11749439207
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e0c0cc3d0003c0000c40f2
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 11941439207
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c0cf03c8c3e3cf803130f7f000003c00f300f3d
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 12005439207
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c0cf03c8c3e3cf803130f7f000003c00f300f3d
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 12069439207
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf23ccbf3230cbf3d00cbc32f0f403130f7f000003c00f300f3d
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3fc0f0c3ff0f003c0030c0cf3e30fbc3efcf8c0f
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 12389439207
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf2fcc80f2f0cbf3d30c8f32f0f403130f7f000003c00f300f3d
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3fc0f0c3ff0f003c0330cccf3e30fbc3efcf8c0f
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 12581439207
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0cf30f8f3d03c8f3e0cc7cc000c7f000003c000300c3d
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 12709439207
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc0cf03c8c3e3cf803130f7f000003c00f300f3d
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 14117439227
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe03fcc3d03c8c3e30300310003000f000c31
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 14117439247
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3e33cbcf2f0fbc3dc0c4c3df030000f000c0c00c40f2
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 14117439267
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8c3df0f7032f0300310003c003033031
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccfff3c8c3e03cb0f233cbc3e
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 14117439327
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f40f230f8c0c0003c000030031
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 14117439427
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f230f80310003c0030f0c3d
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 14117439447
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff33f80f230fbcfe30f4031f0c4c3c0003c00f0f3c3d
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 14117439467
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ef0c80f203fc03130f4c3c0003c00f0f3c3d
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 14117439527
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3fc030f3cc00003c00fc003c0
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e3cf8f3d00c433130f40f2
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 14117439567
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c8c3e03f80310003c0030f0c3d
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 14117439587
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f230f80310003c0030f0c3d
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 15397439207
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03c8c3e00c4000f000c3d
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 16677439207
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03c8c3e00c4000f000c3d
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 18405439207
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30fbc0330fcc3d0003c0000c40f2
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 18469439207
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30fbc0330fcc3d0003c0000c40f2
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 18661439207
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff0ccc3f03ffc3d03c80310003c0030f4c3e
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 19045439207
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfd03c8c3d0003c0000c7c3d
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 20517439207
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80ff03c8c3d3cf4c3e00c43c0ff03f000003c00f300331
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 21797439227
noncomputable def c535tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7da00456d300778115b4c7b5e0456d320d78115b4c835e0001081f6800004200000000040007780004087b5e00010821680000420
noncomputable def c535tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6bec8ace151afb0008854b42c0022150efb22b38547da159d6d321685675b4c01df59d6d31ed7d675b4c835f59d6d30efb0008854
noncomputable def c535tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2295661157196) c535tlll c535tllr
noncomputable def c535tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb41a0022af40038008abd3bda0022af5af68008abd00000008a0400022b32813bed3ace151afb4eb3854b42d3ace1500004eb3281
noncomputable def c535tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1afb00085c16bdb3aceaf6d06ceb3abd3bec0021704003ceb3abd3bda8aceaf5af6a2b3abdb41a8aceaf4ef6ceb3abd
noncomputable def c535tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 975911613) c535tlrl c535tlrr
noncomputable def c535tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3095365630036) c535tll c535tlr
noncomputable def c535trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe8acde58000004538200015994e0800380027963bed3acd705afb4eb35c13bec8acd705afb22b35c1b42c8acd706d0b4eb35c1
noncomputable def c535trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1de042db68ef6ceb37ae6bdb3acdebad06ceb37ae3bda8acdeb9af6a2b37ae3bda0021eb9af680087aeb41a0021ebad06a2b37ae
noncomputable def c535trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022048150) c535trll c535trlr
noncomputable def c535trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x159d667df68566b6da85a159adb68000011599f01df59adb69ed7d66b6da835e042db69f68010b6da85a0042db6a0d7d66b6da
noncomputable def c535trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x216856759b77b5f59d66de0d7d6759b77da159d66de16801159b77b5e04566de0d781159b77da004566dc077d6759b7
noncomputable def c535trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32079174071) c535trrl c535trrr
noncomputable def c535tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119433238234) c535trl c535trr
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3095329277377) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x159d408aceb3456600200010000), (unpackWindows 13 3 5 0x5a166bec77da1683ed0835ef6bc077da0d6bda77b40038000), c535t⟩
theorem c535tlll_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tlll.values = true := by
  decide +kernel
theorem c535tllr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tllr.values = true := by
  decide +kernel
theorem c535tll_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2295661157196) c535tlll c535tllr (by decide +kernel) c535tlll_closed c535tllr_closed
theorem c535tlrl_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tlrl.values = true := by
  decide +kernel
theorem c535tlrr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tlrr.values = true := by
  decide +kernel
theorem c535tlr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 975911613) c535tlrl c535tlrr (by decide +kernel) c535tlrl_closed c535tlrr_closed
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3095365630036) c535tll c535tlr (by decide +kernel) c535tll_closed c535tlr_closed
theorem c535trll_closed : every (GhostNGram.checkLocal c535M c535S 2) c535trll.values = true := by
  decide +kernel
theorem c535trlr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535trlr.values = true := by
  decide +kernel
theorem c535trl_closed : every (GhostNGram.checkLocal c535M c535S 2) c535trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022048150) c535trll c535trlr (by decide +kernel) c535trll_closed c535trlr_closed
theorem c535trrl_closed : every (GhostNGram.checkLocal c535M c535S 2) c535trrl.values = true := by
  decide +kernel
theorem c535trrr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535trrr.values = true := by
  decide +kernel
theorem c535trr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32079174071) c535trrl c535trrr (by decide +kernel) c535trrl_closed c535trrr_closed
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119433238234) c535trl c535trr (by decide +kernel) c535trl_closed c535trr_closed
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 2) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3095329277377) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 21797439287
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03f003fc303e003c80ff20cff8f0f100fc4f0cc00000f000000c4303d
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 2) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 21797439327
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf303fc00003c00fc0000c
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe03fcc3e3cf8cfe3cf40f200c43f130f43f2
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 21797439347
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f0cf333fccf303fc00003c00fc03c0c
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cf8cfe3ff83f230f4f3d03c8c3e
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part078
