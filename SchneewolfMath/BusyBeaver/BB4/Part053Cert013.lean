import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def c907M : Machine 4 := unpackMachine4 4874397207
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15550130ac972a40000c080550130ac90000d488a040000130695939404c2b26aa90009818000a00260a0aa900098180000000040000041a910072a400260600000002281
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x155500009270154983649c000260d483548c000120c05500004839394000249caaa800954272aa0025508aa90130736000a0001428002c1a950a549c002550aaaa8009542
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931583615746) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1304c1b06a40048000), (unpackWindows 12 3 5 0xaaaae554aaad55272a455495272aaa939402a80028000), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 2) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 2) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 2) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931583615746) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 4877597207
noncomputable def c908tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36ac0009a582ab004b69036ac012da402ab000269636ac00099180000000040000049e91002ab000264600028009928
noncomputable def c908tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56d496d37855b50134de1015496d37855b50132de10000f488a040000132795015404cb7840550134de1
noncomputable def c908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c908tll c908tlr
noncomputable def c908trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad812d552dab60025528aad8009552dab60025548aac013283e000a0001428002c9e950adab00002c98aad800954a
noncomputable def c908trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56200025b2c055264fc2756d400270dc000264f483560c000120c0550000483562c000120d5b50000c27
noncomputable def c908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3757426529618) c908trl c908trr
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3757022642946) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x99264f025b27a40048000), (unpackWindows 8 3 5 0xdab6556f6ac155856d402a80028000), c908t⟩
theorem c908tll_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tll.values = true := by
  decide +kernel
theorem c908tlr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tlr.values = true := by
  decide +kernel
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c908tll c908tlr (by decide +kernel) c908tll_closed c908tlr_closed
theorem c908trl_closed : every (GhostNGram.checkLocal c908M c908S 2) c908trl.values = true := by
  decide +kernel
theorem c908trr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908trr.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3757426529618) c908trl c908trr (by decide +kernel) c908trl_closed c908trr_closed
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 2) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3757022642946) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 4883997207
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c008333d0c0080f31000c4303100cf4fcc03c3003cc0330000000300000c000c30003c0
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3333cc0cf0333fc333f30ccc333033cfc033c0c38c033c3038fc020cf0b000e00c38cc33
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 2) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 4890397207
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcaac0000c095950130cd9b2ac0000c08b350130cd9000004c1a54002c2b09a9559404c33640000002281000a00260a00552615868b2ac00260600000000100000106a44026ab0009818caac00260600003522281
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2cd404c2d5c055260db272ab404c2aed5650000b270154000120c000260d48356540002c9c055260ed5acab20025508059a6155429ab20025508002c1a950a2aac04c1cda6ab0009542b2b200255095630000483
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089930) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x130a81304c1b06a40048000), (unpackWindows 13 3 5 0x6559b2b335672ab59569aac02cd5952aca2cd402a80028000), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 2) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 2) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 2) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089930) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 4893597207
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0203cc4033d0c00803c00000030c00f3000031
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf30ccc0cf33033cc033c003b0c0ec0c38cc33
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 2) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 4899997207
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4ef06952aa803a26f400000022810000d388a0400000f0695000a89de0a154780074400000000040000041a7100000a001e0a1547a277440
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x551d13bd30155744ef4c0005e0d3830154783687c0555e0da1f2aa93bc1ed80550000383000a0001428002c1a750a2aa803c1ed80001e0d383
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732911536573) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x44ef744ce89cef001e17834f06cee801d1069c0038000), (unpackWindows 4 3 5 0x2aa802a80028000), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 2) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732911536573) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 4903197207
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x662200257257728000302000004c9e562bb81327955d2200257262bb800028100000008a0577280099180000000040000049e9100000a00264c00003d22281
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2915a64fa5fc456993e97c05600004830000993d20c056264fc278ae804ca2f8acc01328be000b27a582a9158000ba6c4560002e9ae530000483
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090186) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1324c9f27a40048000), (unpackWindows 11 3 5 0x56622bbc5746622ba44056622ba456bb940028000), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 2) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090186) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 4906397207
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15550130ac97aa40000c080550130ac90000d488a04000013069593d404c2b26aa90009818000a00260a0aa900098180000000040000041a91007aa400260600000002281
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x155500009270154983649c000260d483548c000120c055000048393d4000249caaa80095427aaa0025508aa901307b6000a0001428002c1a950a549e002550aaaa8009542
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931583615746) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1304c1b06a40048000), (unpackWindows 12 3 5 0xaaaaf554aaad5527aa45549527aaaa93d402a80028000), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 2) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931583615746) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 4915997207
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa2ac0000c0b6ab0000302551404c37640000130695000b07e26a55b50130dd900000008a0400280098280154983f1628ab00098180000000040000041a9100daac00260600003522281
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55260db272cd404c28fd5450000b270154000120c000260d48356d40002c9f6ad80095420166983d58a6aa0009542000b06a5428aab01307b6a2b600255095630000483
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089930) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x98260f4c1b06a40048000), (unpackWindows 12 3 5 0xdab7456f6ab51569aa802cd5b52a8a2cd402a80028000), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 2) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089930) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 4922397207
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2eaa0000302000a00014295750130bd1000004c1a571250130bd192a80000c08002800982800000008a064aa00098180000000040000041a9100baa800260600003522281
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x154983689caac013093f0000983520f1250000a2755d4000289c055260fc52550c000120e4ab80095422aa804c1ed95890009542baae00255080550000483
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739939594) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1304c1b06a40048000), (unpackWindows 11 3 5 0x5562eabc957baa925515892aeac49402a80028000), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 2) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739939594) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 4925597207
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300203cc4033d03cf433c00000030c000f000031
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf033ccccf33033cc033c00fb033ec3cf8c0f3
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 2) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 6144797207
noncomputable def c918tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x328a0007b5000000008a073340007b504650001ed40a8a0007b502a2803aece328a00ebb380000000040000041a7100000a001e0827340007b50
noncomputable def c918tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x465075db34405400f6cd1465003db3440541d76cd1466603da684a8c80f69a1000003c1a5673980f69a1cce603da68728c80f69a1
noncomputable def c918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 55452289) c918tll c918tlr
noncomputable def c918trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a280000e0ca8c80eb45aca3203ad16805400003834666001d168a8c800745a000b069d02a739800745acce6001d16b28c800745a
noncomputable def c918trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x451c001d70c0541e0da1f4650001e8bca8a00f0737ccd0000287d1940000a1f45280000e0c0001e0d3839cd0000287f28a0000a1f
noncomputable def c918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3473017930627) c918trl c918trr
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089674) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x781e0d01d7069c0038000), (unpackWindows 13 3 5 0x65192a339450a8a2333cce739cd19466689cd002a00028000), c918t⟩
theorem c918tll_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tll.values = true := by
  decide +kernel
theorem c918tlr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tlr.values = true := by
  decide +kernel
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 55452289) c918tll c918tlr (by decide +kernel) c918tll_closed c918tlr_closed
theorem c918trl_closed : every (GhostNGram.checkLocal c918M c918S 2) c918trl.values = true := by
  decide +kernel
theorem c918trr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918trr.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3473017930627) c918trl c918trr (by decide +kernel) c918trl_closed c918trr_closed
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 2) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089674) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 8704797207
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d30080310cc403d33003c00000c003c00fc0
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fcccc0f33308fc2c0cf0f3
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 9984797207
noncomputable def c920tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c7fc000c43c00000cc0f300fc0
noncomputable def c920tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bf3d300833d0cc4f31fcc4f3d
noncomputable def c920tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c920tll c920tlr
noncomputable def c920trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf033ccccfc2fc08cc2f30bfc2
noncomputable def c920trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cccff33c0cfcfcf00fcc3f0cf
noncomputable def c920tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c920trl c920trr
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c920t⟩
theorem c920tll_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tll.values = true := by
  decide +kernel
theorem c920tlr_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tlr.values = true := by
  decide +kernel
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c920tll c920tlr (by decide +kernel) c920tll_closed c920tlr_closed
theorem c920trl_closed : every (GhostNGram.checkLocal c920M c920S 1) c920trl.values = true := by
  decide +kernel
theorem c920trr_closed : every (GhostNGram.checkLocal c920M c920S 1) c920trr.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c920trl c920trr (by decide +kernel) c920trl_closed c920trr_closed
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 11264797207
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330833d3008f023f000310000cc00f00331
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33f0f3c0cf33303cf3f3
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 12544797367
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08cc20cf4c020c080cc00c43c00000cc03f00331
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcfcf00fcc3c0f3c3cf333c0ccc333ccc3f3
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 12544797567
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf08fc23c0833d3008cc200c4fc003f0cc000000c00f00331
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cfc03f30fc33c0f3c3cf33330cc3333ccf3f3
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 16384797207
noncomputable def c924t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303fcccff300cc30020cf080cf300cf40f31cc0f403c00000030c0000c7333d
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c924t⟩
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  decide +kernel
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 17690397207
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf08033d0c0083c0200f0000310000030c00f3000f31
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333fcc333033ccc0ffccc38c033cc038cc0ecf038cc33
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 2) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 17699997207
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaaa80e89bd00000008a0400034e2281000003c1a5400280078280000000040000041a710055de001d0815578007440
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x551d13bdf00007834e0c0551e0da9f0154744ef5caab80e87ce000a0001428002c1a750a2aaa03c1ed80550000383
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733232400829) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x781e0d01d1069c0038000), (unpackWindows 5 3 5 0x15572aaa02a80028000), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 2) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733232400829) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 17703197207
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x666200257257728000302000004c9e562bb81327955d6200257262bb800028100000008a0577280099180000000040000049e9100000a00264c00003d22281
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b15a64fadfcc56993eb7c05600004830000993d20c056264fca78aea04ca2f8acc81328be000b27a582ab158000ba6cc560002e9ae530000483
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090186) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1324c9f27a40048000), (unpackWindows 11 3 5 0x56662bbc5756662bac4056662bac56bb940028000), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 2) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090186) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 17722397207
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333fc0cf3303fcccfecccf8c0fe300cc33c200cf43002000c400000c30003c003cc7303e
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 2) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 17725597207
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303fcccff300cf303ecccf80cf30c0080f3100cf403c00000030c0000c433c2
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 2) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 21504797207
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330833d3008f023f000310000cc00f00331
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f3c0cf33303cf3f3
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 22794397207
noncomputable def c931tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd488a04002800982800000008a05d3c00098180000000040000041a91002cf00026062b3c0009818
noncomputable def c931tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9d6604c2b840598130ae1c3a604c2b86b3a80179a99e1c005e6a4b3a80179a974ea005e6a4002c1b79a9
noncomputable def c931tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1246869) c931tll c931tlr
noncomputable def c931trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xacea0025508b3a800954274ea0025508b3c0130736acf00000c08002800050a000b06a542a7870009542
noncomputable def c931trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1549836e9f0e50000ba79d540002e9c05500004839d660003178059a60dc5e9e0c000120c000260d483
noncomputable def c931tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3361214565470) c931trl c931trr
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008970953474) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1304c1b06a40048000), (unpackWindows 12 3 5 0xacf0e9e0b3c567574ea59d6759e1d301673c380028000), c931t⟩
theorem c931tll_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tll.values = true := by
  decide +kernel
theorem c931tlr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tlr.values = true := by
  decide +kernel
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1246869) c931tll c931tlr (by decide +kernel) c931tll_closed c931tlr_closed
theorem c931trl_closed : every (GhostNGram.checkLocal c931M c931S 2) c931trl.values = true := by
  decide +kernel
theorem c931trr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931trr.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3361214565470) c931trl c931trr (by decide +kernel) c931trl_closed c931trr_closed
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 2) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008970953474) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 22797597207
noncomputable def c932tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc40310cc4cf10f00fc00000cc0f303fc0
noncomputable def c932tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330bffd3008f02fcf43fdffc433d3cf4ffd
noncomputable def c932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c932tll c932tlr
noncomputable def c932trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f30fcf033cccc0f3f338fcef03bf0e333bfce
noncomputable def c932trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccffc0ff33f03ffcff
noncomputable def c932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c932trl c932trr
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c932t⟩
theorem c932tll_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tll.values = true := by
  decide +kernel
theorem c932tlr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tlr.values = true := by
  decide +kernel
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c932tll c932tlr (by decide +kernel) c932tll_closed c932tlr_closed
theorem c932trl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932trl.values = true := by
  decide +kernel
theorem c932trr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932trr.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c932trl c932trr (by decide +kernel) c932trl_closed c932trr_closed
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 22807197207
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f08f023308f3d30f433d30083f10cc4cf13f0000033003c000c4ff1
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff03ff0ffc0ff0f3cfcf33fcccffcec0cfccefc38cce3f380f3
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 22810397207
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x38cc23f08c020cf40023c08cf100c43310f000000300cc03f00ff1
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3ff3f303cf0f3c0fc33300cf033f33bc0e3c3bf0eff3b333
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 22813597207
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0e3308fc2300833d03f4f0233c40310cc43c00000cc03f00ff1
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffccff03f30fcf3f0fcc0f3c3cf033f33bfcecccf3f3
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 22823197207
noncomputable def c936tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc7f31f0c433133c4fc0ff03cc00000cc00f00031
noncomputable def c936tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf008f023ff7ffd300bf3df3f433dffc7c3d3cf43fd
noncomputable def c936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c936tll c936tlr
noncomputable def c936trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333303cfffef3f8ffec0cfc3efcf8fc2330bcc2ff08cfe
noncomputable def c936trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3ff03f0fcf3f3ccfccff
noncomputable def c936tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c936trl c936trr
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c936t⟩
theorem c936tll_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tll.values = true := by
  decide +kernel
theorem c936tlr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tlr.values = true := by
  decide +kernel
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c936tll c936tlr (by decide +kernel) c936tll_closed c936tlr_closed
theorem c936trl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936trl.values = true := by
  decide +kernel
theorem c936trr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936trr.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c936trl c936trr (by decide +kernel) c936trl_closed c936trr_closed
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 22826397207
noncomputable def c937tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff10cc4cf1f3c4fc0ff03cc00000cc00f00031
noncomputable def c937tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f023308c02f008f020ff4ffd0cf4f3dfcf7ffd
noncomputable def c937tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c937tll c937tlr
noncomputable def c937trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3fffb033cccccfef3fbc3e3f0bfc2fcf8ffe
noncomputable def c937trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffcfcf03fccfccff
noncomputable def c937tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c937trl c937trr
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c937t⟩
theorem c937tll_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tll.values = true := by
  decide +kernel
theorem c937tlr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tlr.values = true := by
  decide +kernel
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c937tll c937tlr (by decide +kernel) c937tll_closed c937tlr_closed
theorem c937trl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937trl.values = true := by
  decide +kernel
theorem c937trr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937trr.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c937trl c937trr (by decide +kernel) c937trl_closed c937trr_closed
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 22829597207
noncomputable def c938tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33d03cc433f10ffc40fc00000030c000f000031
noncomputable def c938tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f833c20ff08fffd3f3f4f3fd03ff43002
noncomputable def c938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c938tll c938tlr
noncomputable def c938trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fff03ffccfc0cf33cff8fffe300cc0ff3
noncomputable def c938trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffccfff0fffc33ff333fffcff30ffff3ff
noncomputable def c938tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c938trl c938trr
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64766) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c938t⟩
theorem c938tll_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tll.values = true := by
  decide +kernel
theorem c938tlr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tlr.values = true := by
  decide +kernel
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c938tll c938tlr (by decide +kernel) c938tll_closed c938tlr_closed
theorem c938trl_closed : every (GhostNGram.checkLocal c938M c938S 2) c938trl.values = true := by
  decide +kernel
theorem c938trr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938trr.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c938trl c938trr (by decide +kernel) c938trl_closed c938trr_closed
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 2) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64766) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 22839197207
noncomputable def c939tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc433133c4fc00000cc00f00031
noncomputable def c939tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08f023308ffd0cf4cfd0ff4c02
noncomputable def c939tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c939tll c939tlr
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f0fcf3f3ccfc0f3c0cf3333ffbf3e33fbcfefffb0f3
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939tll_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tll.values = true := by
  decide +kernel
theorem c939tlr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tlr.values = true := by
  decide +kernel
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c939tll c939tlr (by decide +kernel) c939tll_closed c939tlr_closed
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 22842397207
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f83c23f08f020cf4c0233083f10cc4cf13f0000033003c000c4ff1
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff33fcfcf03f03fc0f3c0cf3333ff8cfef3f83fefffb0f3
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 22845597207
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3e3308fc2300833d0ff4f0233c40310cc43c00000cc03f00ff1
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffcfffc3ff03fccfccff0fcc0f3c3cf033f3fbffecccf3f3
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 24064797207
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330833d3008f023f000310000cc00f00331
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f3c0cf33303cf3f3
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 25344797367
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08cc20cf4c020c083cc00c43c00000cc03f00331
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3fcf03fccfccf30fcc0f3c0cf333c3cf3f3
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 25344797567
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c23f08f020cf4c0233083fc00c43c00000cc03f00331
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0ff33fc3fc3f3cfcf0f3cccc0f333ccff3
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 1107845327
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc02f038031000000c3030cf1
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 1107917347
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0333008c0ef0380f133c4c0c000000c00c400d
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 1107981347
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0cc03d3008c0e00c40f1000000c3030cf1
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 1107997347
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d33c43f13fc4f0c0000c0c0c30031
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0cf33303cccce3c0bc0efc3bcce
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 1107845367
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00ef038cf10000c0c00c4c02
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 2387845387
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ec0cccf10000c0c00c4c02
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 3667845387
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ec0cccf10000c0c00c4c02
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 4947845387
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033003fc0e3008c0e00cc0f133c4c0c000000c00c4002
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 6227845387
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc00f303bc0e00cc0f133c4c0c000000c00c4c02
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 8787845387
noncomputable def c954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ec0cccf10000c0c00c4c02
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c954t⟩
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  decide +kernel
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 10067845387
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ec0cccf10000c0c00c4c02
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 11347845387
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033003fc0e3008c0e00cc0f133c4c0c000000c00c4002
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 12627845387
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc00f303bc0e00cc0f133c4c0c000000c00c4c02
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 16467845387
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3ff038c02f00b03333c4c31f0c7c0c0000c0c00c7cf1
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 17747845387
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0ec0cccf10000c0c00c4c02
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 22867845387
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc03f303bc0e00cc0f133c4c0c000000c00c4c02
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 24147845387
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030bc0ec0cccf10000c0c00c4c02
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 25427845387
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3008f0233c43f13fc4f0c00c4c0c000000c0c300f1
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f300ff033cccc0f3333bccef038f0efc38033
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 1107973427
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc3d300bc0e03f00310003c0030f0cf1
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 1107989427
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc4f3c00c4cf1fc03cc00003c000c00c3c
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfccec0cf333f03bf0e3cf4c023c080ce
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 1107893487
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc023c083cd3fc4ccd3f34f3c00c4c3c00003000cf0cf1
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcfcf3c3cccf3cfcfc33cccffcefc3bccec0cff33
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 1107901487
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc023c0830d3334fcd00c4cf10000c3c3cf0ff1
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3ffcff33c3cfcf3c0cfc33fc3bcceff3b333
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 1107909487
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02f038ccd3f34c0200c4cf10000c3c3cf0ff1
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3ffcff33c3cfcf3c0cfc33fc3bcceff3b333
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 1107989487
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bc0e33f4ffd300803133c4c3c00003003cf0ff1
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3ffcff33c3cfcf3c0cfc33f3383ceff3b333
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 4947845527
noncomputable def c969tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f003c003f00c30000000c00033000cf00
noncomputable def c969tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff030fc0f3f0ff3c0f0f0fc3c3ccf000fc
noncomputable def c969tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61500) c969tlll c969tllr
noncomputable def c969tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc43cf13f3c430f10c0c43c3103cc4f0f1
noncomputable def c969tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff08ff020cf08fc020c008f0020f008f302
noncomputable def c969tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c969tlrl c969tlrr
noncomputable def c969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c969tll c969tlr
noncomputable def c969trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3b030e3cc38fc0e3c03bf00ec303bfc0e
noncomputable def c969trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3bfccec0f3bf0ce3fc3bff0ec033b0cce
noncomputable def c969trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200462) c969trll c969trlr
noncomputable def c969trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cccc333f0ccccc33fff38c033f00cfcc33
noncomputable def c969trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3ccccf30f3fcff3f03cfccf3f0fccc0cf
noncomputable def c969trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249651) c969trrl c969trrr
noncomputable def c969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200654) c969trl c969trr
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c969t⟩
theorem c969tlll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlll.values = true := by
  decide +kernel
theorem c969tllr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tllr.values = true := by
  decide +kernel
theorem c969tll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61500) c969tlll c969tllr (by decide +kernel) c969tlll_closed c969tllr_closed
theorem c969tlrl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlrl.values = true := by
  decide +kernel
theorem c969tlrr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlrr.values = true := by
  decide +kernel
theorem c969tlr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c969tlrl c969tlrr (by decide +kernel) c969tlrl_closed c969tlrr_closed
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c969tll c969tlr (by decide +kernel) c969tll_closed c969tlr_closed
theorem c969trll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trll.values = true := by
  decide +kernel
theorem c969trlr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trlr.values = true := by
  decide +kernel
theorem c969trl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200462) c969trll c969trlr (by decide +kernel) c969trll_closed c969trlr_closed
theorem c969trrl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trrl.values = true := by
  decide +kernel
theorem c969trrr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trrr.values = true := by
  decide +kernel
theorem c969trr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249651) c969trrl c969trrr (by decide +kernel) c969trrl_closed c969trrr_closed
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200654) c969trl c969trr (by decide +kernel) c969trl_closed c969trr_closed
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 10067845527
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c433100c4ffcfff0c31f3f00fc33f0c3c00003c0f0f03fc
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc0cffc2f03b00ff30bc02330bcf1fcc4cf13008fc2
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 11347845527
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08cc233c4ff130080fc00c4c3c00003c03cf0331
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcfcf00fcc3f033cccfccef03bf0eff3b0f3
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 22867845527
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08cc233c4ff130080fc00c4c3c00003c03cf0331
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffcfcf03fccff033cccfccef03bf0eff3b0f3
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 24147845527
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0fff038cc23f0b03333c40310cc4c3c00003c003f0c02
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 1107893547
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf033cccff0e3c0bc0ef3380cd33c4ff13cf00000c00c3c00c4c02
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 1107909547
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334c0233c43f13fc4f3c00c4c3c000003c0cf00f1
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cfccec0cf3333c3bf0e3c08c0ef038cce
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 1107917547
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008cf13fc40cd3cf0031000003c30f00f1
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0cc333cccff0e303bc0e3c3bcce
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 1107997547
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc023c08ff133c43f103f4f3c00c4c3c000003c0cf00f1
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f3c0cf333c3cfcce3f3bf0ef038f0e333bfce
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 1107845567
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf033cccc0cef03bf0ef338c0233c4ff13cf00000c00c3c00c4f02
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 2387845587
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008cf10fc4ff10cf0f3c000003c30f0031
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcccc0f3c3cfccef03bf0e333b033
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 4947845587
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf003bc0ec0cccf10000c3c00c4c02
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 6227845587
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf023038ff133c43f13008f3c00c4c3c000003c0cf00f1
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f033f0f3cccc0f3003c033c0cccce3c3bf0ef338333
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 8787845587
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f333c3cfccef03bf0ec0ccc0233c4ff13cf00000c00c3c00c4f02
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 11347845587
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc083f13fc4c023cf00310000c3c0cf0cf1
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcccc0f3c3cfccef03bf0e333b033
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 12627845587
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3008f0233c43f13fc4f3c00c4c3c000003c0cf00f1
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3033c333cccc0f3333bccef038f0efc3b033
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 15187845587
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ec0cccf10000c3c00c4c02
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 17747845587
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc023c08cf10fc4ff10cf0f3c000003c30f0031
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff33303cf0f3333bccef038f0efc3b033
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 22867845587
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0233c43f13fc4f3c0000c3c0cf0031
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcccc0f3c3cfccef03bf0e333b033
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 24147845587
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0bc0ec0cccf10000c3c00c4c02
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 25427845587
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02f0383f13fc4c023cf00310000c3c0cf0cf1
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f303fc0f3c3cc3f3ff3b033333bcce3f3b333
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 1111093387
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0333008c0ef038cf10034031000000c03c4c0d
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 1111093487
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3fc4c0d3c34031000030000f0cf1
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330cf3333ccfcce3c0bc0efc3b033
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 1111093547
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0ccc0d3008c0e03c4cf1000003c00c400d
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 1111093587
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3fc4c0d0c34cf1000003c00c43f1
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0cf33303cccce3c0bc0efc3bcce
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 2391117207
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ec0ccc0d000003133c4c02
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 8791117207
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ec0ccc0d000003133c4c02
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 21591117207
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0d3008c0d3fc400d0c3433103c4cc000000c000c4cf1
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303fccff0f3c0cf33300fff0ef33bc0e3308c0e3c38033
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 1111173227
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303330f4c02f038031000000c0330cf1
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 1111173267
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033300800ef038cf100000cc00c4c3d
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 1111173327
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf033cccff0e3c0bc0ef338f3d3fc4c3d00c40000c000cc33c4c02
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 1111173427
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc3d300bc0e03f00310003c0030f0cf1
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 1111173447
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc02f038cf100000fc00c4c3d
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 2391189207
noncomputable def c1002tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc403100003000303031
noncomputable def c1002tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d0cf733d3cf4c3df3c4ff1ffc7c3d
noncomputable def c1002tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1002tll c1002tlr
noncomputable def c1002trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cef03bf0e0338cc23c080c2c30bcc2
noncomputable def c1002trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3f0f3f33b033cccc00f
noncomputable def c1002tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1002trl c1002trr
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1002t⟩
theorem c1002tll_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tll.values = true := by
  decide +kernel
theorem c1002tlr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tlr.values = true := by
  decide +kernel
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1002tll c1002tlr (by decide +kernel) c1002tll_closed c1002tlr_closed
theorem c1002trl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002trl.values = true := by
  decide +kernel
theorem c1002trr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002trr.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1002trl c1002trr (by decide +kernel) c1002trl_closed c1002trr_closed
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 15191189207
noncomputable def c1003tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4331ccc4f3133000310000c003c03031
noncomputable def c1003tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333d30f7c3d0cf403df3c4ff1ffc703d
noncomputable def c1003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1003tll c1003tlr
noncomputable def c1003trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33bcc2f03bf0e030b0c2fcf4c023c08cc2
noncomputable def c1003trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff333333bccec0cf0f3
noncomputable def c1003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1003trl c1003trr
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1003t⟩
theorem c1003tll_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tll.values = true := by
  decide +kernel
theorem c1003tlr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tlr.values = true := by
  decide +kernel
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1003tll c1003tlr (by decide +kernel) c1003tll_closed c1003tlr_closed
theorem c1003trl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003trl.values = true := by
  decide +kernel
theorem c1003trr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003trr.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1003trl c1003trr (by decide +kernel) c1003trl_closed c1003trr_closed
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 8791197207
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f333c3cfccef03bf0ec0ccc0230f4f3d33c40000c000313fc4f02
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 21591197207
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f08f023308f3d30f433d30083f10cc4cf13f0000033003c000c4ff1
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff03ff0ffc0ff0f3cfcf33fcccffcec0cfccefc38cce3f380f3
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 8797445227
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0ec0cccf1000000c00c4c02
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 8797445247
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0ec0cccf1000000c00c4c02
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 8797445267
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c033303bc0ec0cccf10008031000000c03c4c02
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 8797445287
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff038033c0cccf13008031000000c03c4c0e
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 8797445327
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0ec0cccf1000000c00c4c02
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 8797445347
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0ec0cccf1000000c00c4c02
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 8797445367
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c033303bc0ec0cccf10008031000000c03c4c02
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 8797445387
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff038033c0cccf13008031000000c03c4c0e
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 8797445447
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc0ccc0ff00bcf1300bc0ef0c403130c4c3c000003cf0f0cf1
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 8797445467
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0ec0cccf1000003c00c4c02
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 8797445547
noncomputable def c1016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303cc0ef03b03303c4cf1000003c00c4c02
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1016t⟩
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  decide +kernel
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 8797445567
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc0ec0cc00f33c4c02000003c00c40c2
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 8797445587
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e3fc4c023c08cf1000003c00c43f1
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc3ccc0f0c3f333333bccec0cc0f3
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 10077493207
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0ec0cc00d000003133c4c02
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 11357445207
noncomputable def c1020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c033303bc0ec0cc00230080f1000003133c400e
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1020t⟩
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  decide +kernel
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 12637445207
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc0e00cf03333c4c02000003103c4c0e
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 15197589207
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300833d3cf403d33c4ff130f40313303cc03c000003003c00fc000f1
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f30fc33fc3cc333cccc03ff33bf0e033bc0e0308c0e3c3b033
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 21597445227
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f300bc0ec0cc031000000c0330cf1
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 21597445327
noncomputable def c1024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cff0f330ff033fc3bcceccccf023fc4c0200c40000c000cc33c7c0e
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1024t⟩
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  decide +kernel
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 21597445487
noncomputable def c1025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffc0ec0cccf100000fc00c4c02
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1025t⟩
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  decide +kernel
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 22877493207
noncomputable def c1026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cff0f330ff033fc3bcceccccf020334c0233c40000c000313fc7c0e
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1026t⟩
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  decide +kernel
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 22877573207
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0bc0e3008f023308cf13fc403100003c00cc40fd
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff30ff33f3cff0f3cfcf033f33bfcecccf03f
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 24157445207
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e3c38f020308c0e33c4ff1000003103c4c02
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03f30fc33f0ccf333033bccec0cf0f3
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 25437445207
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef338f02f03bf0e0fc4ff1000003133c4c02
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03ff3f330fc33f03cf0f3ff3b033cccc3f3
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 1123893547
noncomputable def c1030tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f003c30f3f000003c000c03cc0
noncomputable def c1030tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf13fc40f13cf3f3c00c4cf1
noncomputable def c1030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1030tll c1030tlr
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf033cccff3ef0f8f3ef3f8f02f334c020337c0d3c37f0d3334c3e
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1030t⟩
theorem c1030tll_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tll.values = true := by
  decide +kernel
theorem c1030tlr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tlr.values = true := by
  decide +kernel
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1030tll c1030tlr (by decide +kernel) c1030tll_closed c1030tlr_closed
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 1123893567
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cc30023c0f800fe000c430f100003f0000c0f0f00d
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 2403917207
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7c3133c40310003000f000c31
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc3ef034c02f00b033
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 3683917207
noncomputable def c1033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc03cc0fc0ccc02f0f800f3034cf1f3c40310003c00c0c7c0d
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1033t⟩
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  decide +kernel
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 4963917207
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034cf1f3c4c0dc0c40f10003c0000c70f1
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0ff0f8033c008c0230fb033
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 6243917207
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c03330fbc3ec0cfc0df3c4c0d03c4000f00003133c4c02
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 10083917207
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3037cf100340f10003c0000c4cf1
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c0333008c3ef0fb033
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 11363917207
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf10034c0d00c40f10000c00f000cf1
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0cc00f303fc3e300803e30f8033
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 12643917207
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c03330fbc3ec0cfc0df3c4c0d03c4000f00003133c4c02
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 15203917207
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d33c7cf100340310000c00f0000f1
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc0333008c3ef0fb033
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 16483917207
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30ffc3e300bc02c0ccc0d33c7cf130c4000f000031f0c7c0d
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 17763917207
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3fc0cfc02f0f803ff037cf130340310003c0033c4c02
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 19043917207
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333403cd0fc34f00d0cc3430cd0c3c4f3c0000c4f0c000003f0003f3000cf1
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc033f0f3cc3f330c3cc303f0ccccf03300ccc3f3e3c0f8333e300cc0f33
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part053
