import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c1594M : Machine 4 := unpackMachine4 16684449397
noncomputable def c1594tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbcb4804000000320100007ab48052f8e57993c8be355e64f0044e57993c8be395e64f0044d57993c4be203d64f22f880f593c000195e5a400000000180000003d5a400005579690011203d64f12f8d57993c
noncomputable def c1594tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x89780f58ae225e0002279f17800089e8be20000e0804480003824be20000e08002000048e225ebcaf375f179eabcdd0008bcaf3740021eabcdd225e001eb15f178007ac5225e7aaf375f17af2bcdd
noncomputable def c1594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536902309) c1594tll c1594tlr
noncomputable def c1594trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12fbe5795ca8bef55e572804be5795ca012f55e57292fb80f55ca8bee03d57292fbd5795ca000995e52d800200f54b6000955e52d8897e5798ae225f55e62b9f17d5798ae7c5f95e62b804b80f55ca
noncomputable def c1594trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f17af32bc77c5e7acaf1c897af32bc70008bccae9e2f8af2b7e600087acae9c8979eb2bc70112bcadf992f89eab7e68be27aadf9a2f880077d60112001df592f880077d601127aadf992f8af2b7e6
noncomputable def c1594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2404080129482) c1594trl c1594trr
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136613017774) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x195e6abc80f55e567aac0038000), (unpackWindows 7 3 5 0x117c52f8be2f225e02240020000), c1594t⟩
theorem c1594tll_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tll.values = true := by
  decide +kernel
theorem c1594tlr_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tlr.values = true := by
  decide +kernel
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536902309) c1594tll c1594tlr (by decide +kernel) c1594tll_closed c1594tlr_closed
theorem c1594trl_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594trl.values = true := by
  decide +kernel
theorem c1594trr_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594trr.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2404080129482) c1594trl c1594trr (by decide +kernel) c1594trl_closed c1594trr_closed
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136613017774) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 2604449597
noncomputable def c1595tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x4c531baf77ac48c531000f7ac400089baf77ac403931baf77ac400089000f7ac403931000f7ac4000000000018000000000f769000000baf776b84c531000f7ac4
noncomputable def c1595tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1eed201226295eeebde04c6295eeebde000000000032014c62901eebde0000045eeebde00000401eebde0001c901eebde02262901eebde0001c95eeebde0
noncomputable def c1595tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2468617194535620) c1595tlll c1595tllr
noncomputable def c1595tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x72631ddd7bba58a6313dd7bba50000eddd7bba501131ddd7bba50000e3dd7bba5011313dd7bba5000003dd7b71100000ddd7b7110000400007ba5726313dd7bba5
noncomputable def c1595tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x4c538baf775d58c538000f75d500098baf775d503938baf775d500098000f75d503938000f75d50113100007bcd7263100007bcd8a63100007bcd4c538000f75d5
noncomputable def c1595tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2434532919196581) c1595tlrl c1595tlrr
noncomputable def c1595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1592709633) c1595tll c1595tlr
noncomputable def c1595trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x4c629000f78ae8a6310000099e001c9000f78ae22629000f78ae000040000048e011310000099e000890000038222633000003824c63300000382726310000099e
noncomputable def c1595trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x39313dd7b8de4c531000078de8c531000078de000893dd7b8de00004baf774b600089000078de22629baf778ae4c629baf778ae00004000f74b603931000078de
noncomputable def c1595trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1965936834734) c1595trll c1595trlr
noncomputable def c1595trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xe5eeeb4ee0113101eeb4ee7263101eeb4ee8a63101eeb4ee4c531ddd7b8de8c531ddd7b8de8c5313dd7b8de00089ddd7b8de03931ddd7b8de0000e01eeb4ee
noncomputable def c1595trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x4c6295eef5c474c62901ef5c47001c95eef5c47226295eef5c47000045eef5c27001c901ef5c47726315eeeb4ee8a6315eeeb4ee0000401ef5c272262901ef5c47
noncomputable def c1595trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 18903743771886) c1595trrl c1595trrr
noncomputable def c1595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1342715188459742) c1595trl c1595trr
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2468647259305429) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0xddd7b3dd7bbaf77000f75eeeb01eeb0000700000), (unpackWindows 13 4 5 0x8a631726318c5314c53103931011310000e4c62922629001c9000890000400000), c1595t⟩
theorem c1595tlll_closed : every (GhostNGram.checkLocal c1595M c1595S 3) c1595tlll.values = true := by
  decide +kernel
theorem c1595tllr_closed : every (GhostNGram.checkLocal c1595M c1595S 3) c1595tllr.values = true := by
  decide +kernel
theorem c1595tll_closed : every (GhostNGram.checkLocal c1595M c1595S 3) c1595tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2468617194535620) c1595tlll c1595tllr (by decide +kernel) c1595tlll_closed c1595tllr_closed
theorem c1595tlrl_closed : every (GhostNGram.checkLocal c1595M c1595S 3) c1595tlrl.values = true := by
  decide +kernel
theorem c1595tlrr_closed : every (GhostNGram.checkLocal c1595M c1595S 3) c1595tlrr.values = true := by
  decide +kernel
theorem c1595tlr_closed : every (GhostNGram.checkLocal c1595M c1595S 3) c1595tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2434532919196581) c1595tlrl c1595tlrr (by decide +kernel) c1595tlrl_closed c1595tlrr_closed
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 3) c1595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1592709633) c1595tll c1595tlr (by decide +kernel) c1595tll_closed c1595tlr_closed
theorem c1595trll_closed : every (GhostNGram.checkLocal c1595M c1595S 3) c1595trll.values = true := by
  decide +kernel
theorem c1595trlr_closed : every (GhostNGram.checkLocal c1595M c1595S 3) c1595trlr.values = true := by
  decide +kernel
theorem c1595trl_closed : every (GhostNGram.checkLocal c1595M c1595S 3) c1595trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1965936834734) c1595trll c1595trlr (by decide +kernel) c1595trll_closed c1595trlr_closed
theorem c1595trrl_closed : every (GhostNGram.checkLocal c1595M c1595S 3) c1595trrl.values = true := by
  decide +kernel
theorem c1595trrr_closed : every (GhostNGram.checkLocal c1595M c1595S 3) c1595trrr.values = true := by
  decide +kernel
theorem c1595trr_closed : every (GhostNGram.checkLocal c1595M c1595S 3) c1595trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 18903743771886) c1595trrl c1595trrr (by decide +kernel) c1595trrl_closed c1595trrr_closed
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 3) c1595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1342715188459742) c1595trl c1595trr (by decide +kernel) c1595trl_closed c1595trr_closed
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 3) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2468647259305429) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 3884449597
noncomputable def c1596t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff80fcf3c0fbf032000f830fe3c3f40fc1003f433fc000c003f0003043032
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1596t⟩
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596t.values = true := by
  decide +kernel
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 10284449597
noncomputable def c1597tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20007ba52262001ef3400076ed2010000000c8040001eed20100015d3c80633580f7ac401135edeb1000057b76900000000060000000f7690011203deb12335d7b7ac4
noncomputable def c1597tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x803dd2d800257b74b600017ae9e48898800099e9ae2000267931980003825c660000e0a6b8debdbe500097af6f34898debdbe501120000e08002000048e
noncomputable def c1597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2660866489293) c1597tll c1597tlr
noncomputable def c1597trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x131c9ef5eea5c727bd7baa335debd8de8cd6001e378044debd8de01267bd7ba9319d7b75d65c675edd75931980f75d622637aeb33a6b8debacce5c6603dd75804480078de
noncomputable def c1597trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c67dbd74bd719f6f5d2f0009dbd749d3199ef5d2f5c667bd74bc898f6f59f69ae3dbd67d88989ef59f64c73dbd7ba971cf6f5eea9ae27bd67d80021ef5d27
noncomputable def c1597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19854745322) c1597trl c1597trr
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 636201406) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbd7b7aeabdb80f7edea7bd40038000), (unpackWindows 8 3 5 0x5c6698ce6b891318cd602240020000), c1597t⟩
theorem c1597tll_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tll.values = true := by
  decide +kernel
theorem c1597tlr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tlr.values = true := by
  decide +kernel
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2660866489293) c1597tll c1597tlr (by decide +kernel) c1597tll_closed c1597tlr_closed
theorem c1597trl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trl.values = true := by
  decide +kernel
theorem c1597trr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trr.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19854745322) c1597trl c1597trr (by decide +kernel) c1597trl_closed c1597trr_closed
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 636201406) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 14124449597
noncomputable def c1598t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff80fff3c0fbf032000f830fe3c3f40fc1003f433fc000c003f0003043032
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1598t⟩
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598t.values = true := by
  decide +kernel
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 16684449597
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f032000fbf0fd003f4f0fd0c0cbf3fc0030433fc000c003f03cff00fc1
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcff80fff0fffc03fe0cff8f0fefc0f830fefc3f8f3fe
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 20524449597
noncomputable def c1600tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11379de791395de779e4011359de791395d6779e45e5759de79004480f59bc4e5603d66f000056776900000000060000000f5690000179dda4179580f59bc
noncomputable def c1600tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2000048e225e000227804480003824be20000e096f880003820008001ea948978007ac50000000c8040001ead20100013bb48072b78007ac5
noncomputable def c1600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620778121700) c1600tll c1600tlr
noncomputable def c1600trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e56001df5979580077d6227379dd73b2bcde775ce0112001df5b2bc80f55ce227359dd7380025e774b6000803d52d800256774b6227203d573b2bcd6775ce
noncomputable def c1600trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x89ccef3bafcaf33bceebc0024ef3ba722727aceebf2bc9eb3baf4e573bcf379795cef3cde4e567acf3797959eb3cde01133bcf3780021eb3ba7
noncomputable def c1600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18420022494) c1600trl c1600trr
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3485231745182) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x179deb3b80f59de67acc0038000), (unpackWindows 9 3 5 0x6579227395bc897af2b4e5602240020000), c1600t⟩
theorem c1600tll_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tll.values = true := by
  decide +kernel
theorem c1600tlr_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tlr.values = true := by
  decide +kernel
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620778121700) c1600tll c1600tlr (by decide +kernel) c1600tll_closed c1600tlr_closed
theorem c1600trl_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600trl.values = true := by
  decide +kernel
theorem c1600trr_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600trr.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18420022494) c1600trl c1600trr (by decide +kernel) c1600trl_closed c1600trr_closed
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3485231745182) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 21804449597
noncomputable def c1601tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x66ed20100017ae5c44000000320176d75cdeb123b5d737ac400007bb4805db580f7ac48ed603deb1000057376b80000000060000000f7690011203deb10044d737ac4
noncomputable def c1601tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdae2000267800200f74b65c660000e08002000048e2262000267b6b8deb9bed01120000e080075eb9bed2262001ef376b88007bcd22637ae6fb53198000382
noncomputable def c1601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536902565) c1601tll c1601tlr
noncomputable def c1601trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23b5deb98de001c7bd7798044deb98de76d6001e37a3b580078de76d77ae637931dd7375d65c775cdd75971d80f75d603b603dd75931d80f75d603b75cdd75804480078de
noncomputable def c1601trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c779bd72bd71de6f5caf4c767bd72bd71d9ef5caf03b79bd72bc0021ef5ca700099bd729c898e6f5de6dae27bd779800766f5de6dae39bd77980ed9ef5caf
noncomputable def c1601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590724685286) c1601trl c1601trr
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 628323510) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17ae6b9b80f7cdea7bd40038000), (unpackWindows 11 3 5 0xb8ed31d81dbdae244c4007476b76d602240020000), c1601t⟩
theorem c1601tll_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tll.values = true := by
  decide +kernel
theorem c1601tlr_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tlr.values = true := by
  decide +kernel
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536902565) c1601tll c1601tlr (by decide +kernel) c1601tll_closed c1601tlr_closed
theorem c1601trl_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601trl.values = true := by
  decide +kernel
theorem c1601trr_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601trr.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590724685286) c1601trl c1601trr (by decide +kernel) c1601trl_closed c1601trr_closed
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 628323510) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 23084449597
noncomputable def c1602tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03e03fc8003e0c0c8f0fdfc3f7f03203f07f3fc0030433fc000c003f03cff000fd
noncomputable def c1602tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcffffffff83ffe3fff80ffffcff833fe3cffbf0fe0c3f8f0fe00ff80ffe
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1602t⟩
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602tl.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602tr.values = true := by
  decide +kernel
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 108473237
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3200f80c100c000c03300fd
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 108473257
noncomputable def c1604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c300c8c3200f80c100f40cc00c000c00040fd
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1604t⟩
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  decide +kernel
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 108473277
noncomputable def c1605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c803e030403003300fd
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1605t⟩
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  decide +kernel
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 108473337
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83c33fc8f3233c803e0ff40c103f40cc00c03300f30c32
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 108473377
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83c33fc8f3233c803e30c80fd0ff43cc00c00cc0304332
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 7980473217
noncomputable def c1608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0cf8ff200f83c33cc83fd30c80c100c033003f4cf2
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1608t⟩
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  decide +kernel
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 428473217
noncomputable def c1609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf83c333c8ff200f83fd30c80c100c033003f4f32
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1609t⟩
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  decide +kernel
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 556473217
noncomputable def c1610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf83c333c8ff200f8c320cc80fd00c00c10ff4f32
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1610t⟩
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  decide +kernel
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 748473237
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccc3200fb3f303f40c1c304ccc00c300cf3330fd
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 748473257
noncomputable def c1612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c1c0f7ccc00c3c0c3333001
noncomputable def c1612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf300c8c3200fbcf3
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1612t⟩
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tl.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tr.values = true := by
  decide +kernel
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 748473277
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcc03ec0fb3f3c3f70c103f7ccc00c0ccc0304c32
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 748473337
noncomputable def c1614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83f33fc8f3233c803e0ff40c103f4ccc00c030c3f30c32
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1614t⟩
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  decide +kernel
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 8492473217
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0cf83f33fc8f3233c803e3ff4cfd0ff40c100c033003f4c32
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 4908473217
noncomputable def c1616tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2000048e000878ad23a4d780003824d5a001e2f40448000382ab5e0000e0800200078a5949a001e2f40000003201000000006000001e2b1800001158c806b2680078bd
noncomputable def c1616tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d6403c64dc89a80f1937000003c564e52900f1937aca403c64deb2900076c64d64001db1804480f1aaeac9a0001e79356800079e94a4001db1889a80076c6
noncomputable def c1616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2552955406238) c1616tl c1616tr
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e278ac0038000), (unpackWindows 10 3 5 0x89aa6b2aca52949356d64d949a02240020000), c1616t⟩
theorem c1616tl_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tl.values = true := by
  decide +kernel
theorem c1616tr_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tr.values = true := by
  decide +kernel
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2552955406238) c1616tl c1616tr (by decide +kernel) c1616tl_closed c1616tr_closed
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 6188473217
noncomputable def c1617tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2000058edbe60000e0bcbd8000382c796001efb71ec013df415ede001ef3404580003820008001eeb400000032010001768c8077880009ed0000000006000001eed180f6200027b417bc013df41
noncomputable def c1617tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x31ec000785f22f603df0fd7bc000785fde3c03df0bf7880000a1ff620000287fd8f00f7c2fc428000120f78f00095f6f63c00257d804580f7db65ede000267b1e58000da622f6001df7800000f7693
noncomputable def c1617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 569300366) c1617tl c1617tr
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73dda00240038000), (unpackWindows 12 3 5 0xf63dbc788bde3d85ef1ec437882f6fc796022c0020000), c1617t⟩
theorem c1617tl_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tl.values = true := by
  decide +kernel
theorem c1617tr_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tr.values = true := by
  decide +kernel
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 569300366) c1617tl c1617tr (by decide +kernel) c1617tl_closed c1617tr_closed
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 10028473217
noncomputable def c1618tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4f3dfcf40fd03043c100c03f00c0433d
noncomputable def c1618tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f233cbcf2f0c8f323ff7ffd30cbf32
noncomputable def c1618tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1618tll c1618tlr
noncomputable def c1618trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbf3e03f8cfef0f833effc803e30f8f3e
noncomputable def c1618trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf0fcc0cf3ffbffe03ccccf
noncomputable def c1618tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1618trl c1618trr
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1618t⟩
theorem c1618tll_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tll.values = true := by
  decide +kernel
theorem c1618tlr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tlr.values = true := by
  decide +kernel
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1618tll c1618tlr (by decide +kernel) c1618tll_closed c1618tlr_closed
theorem c1618trl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618trl.values = true := by
  decide +kernel
theorem c1618trr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618trr.values = true := by
  decide +kernel
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1618trl c1618trr (by decide +kernel) c1618trl_closed c1618trr_closed
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 11308473217
noncomputable def c1619tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f43c100c03f003040fd
noncomputable def c1619tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233c8332fff4c32f0c8f32
noncomputable def c1619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1619tll c1619tlr
noncomputable def c1619trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1619trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3fffef3f83fe3ff83f3
noncomputable def c1619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1619trl c1619trr
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1619t⟩
theorem c1619tll_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tll.values = true := by
  decide +kernel
theorem c1619tlr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tlr.values = true := by
  decide +kernel
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1619tll c1619tlr (by decide +kernel) c1619tll_closed c1619tlr_closed
theorem c1619trl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619trl.values = true := by
  decide +kernel
theorem c1619trr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619trr.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1619trl c1619trr (by decide +kernel) c1619trl_closed c1619trr_closed
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 12588473217
noncomputable def c1620tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03043c100c00f00fc00fd
noncomputable def c1620tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ff2ffc803efcc8cf230cbc323ccbcf2
noncomputable def c1620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1620tll c1620tlr
noncomputable def c1620trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c1620trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f0f3cfcff03c30f0fcc00f303cf0f
noncomputable def c1620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1620trl c1620trr
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1620t⟩
theorem c1620tll_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tll.values = true := by
  decide +kernel
theorem c1620tlr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tlr.values = true := by
  decide +kernel
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1620tll c1620tlr (by decide +kernel) c1620tll_closed c1620tlr_closed
theorem c1620trl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620trl.values = true := by
  decide +kernel
theorem c1620trr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620trr.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1620trl c1620trr (by decide +kernel) c1620trl_closed c1620trr_closed
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 16428473217
noncomputable def c1621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c803e3ff7ffd30c80fd33f40c100c03f00f07cfd
noncomputable def c1621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0fcc3fff3f83fef0f80fe33f8ffe
noncomputable def c1621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1621tl c1621tr
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1621t⟩
theorem c1621tl_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tl.values = true := by
  decide +kernel
theorem c1621tr_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tr.values = true := by
  decide +kernel
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1621tl c1621tr (by decide +kernel) c1621tl_closed c1621tr_closed
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 17708473217
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fbcfd30cbc320f040fd00c03f00304cfd
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff0ff8ffe03f8cfef3fbffe
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 22828473217
noncomputable def c1623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc320ff4ffdfff40fd33f40c100c03f00f07cfd
noncomputable def c1623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83f30fffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1623t⟩
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  decide +kernel
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 24108473217
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f200fbcfd30cbc320f040fd00c03f00304cfd
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0fcc3fff3f83fef0f80fe33f8ffe
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 25388473217
noncomputable def c1625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fbcfd30cbc320f040fd00c03f00304cfd
noncomputable def c1625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff0ff8ffe03f8cfef3fbffe
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1625t⟩
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tl.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tr.values = true := by
  decide +kernel
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 2348641257
noncomputable def c1626tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f04ffc103f0400c1c03070fc100004000cf003303f0000c003f0f0fc30001
noncomputable def c1626tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc033cf0cfc03cfc3fe003cc00cf00ff830fecc3f8003e0c0cbf0323c0fb03fe
noncomputable def c1626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1626tl c1626tr
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1626t⟩
theorem c1626tl_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626tl.values = true := by
  decide +kernel
theorem c1626tr_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626tr.values = true := by
  decide +kernel
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1626tl c1626tr (by decide +kernel) c1626tl_closed c1626tr_closed
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 2412641257
noncomputable def c1627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc83c1cf04fc100040c100c000cc0330c1
noncomputable def c1627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f0f3033f0cf03fb0fef0c803e30f80f3
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1627t⟩
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tl.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tr.values = true := by
  decide +kernel
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 1708641277
noncomputable def c1628t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c03cf00cf830f2000f800c3000c800c103304000c000c00330003303032
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1628t⟩
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628t.values = true := by
  decide +kernel
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 2412641277
noncomputable def c1629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb3c13f0403203070c100c000cc0303c1
noncomputable def c1629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc3cc0cfc33f0fe00f8c3e03f80f3
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1629t⟩
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tl.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tr.values = true := by
  decide +kernel
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 2348641297
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1003300c00c00f0c3c00c1
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf00cc0cfc33c0fef0c803e30fb0fe
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 1708641357
noncomputable def c1631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c80010c040c10c300cc00c033000303cc
noncomputable def c1631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c33e030c3c30fc8ff23cc80f233c803e
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1631t⟩
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tl.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tr.values = true := by
  decide +kernel
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 1708641377
noncomputable def c1632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c0c3033c03e3cc8cf20cf8c3203040320c300300cc000c0330332
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1632t⟩
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  decide +kernel
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 2348641377
noncomputable def c1633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30f803230cbc32c0300c100c03f000303c1
noncomputable def c1633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0f3033cccf0ff8ffe03f8cfef3fbffe
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1633t⟩
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tl.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tr.values = true := by
  decide +kernel
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 2412641377
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccf03f803e30f80f330c83c100cb00c00c000c0307c32
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 2348641397
noncomputable def c1635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf3230c80c10f07c32033030ccc3000c00c00f0c0330cc
noncomputable def c1635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033c3333cccccf00ccf3e03f8c3ef3c803e0cf8c33
noncomputable def c1635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1635tl c1635tr
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1635t⟩
theorem c1635tl_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635tl.values = true := by
  decide +kernel
theorem c1635tr_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635tr.values = true := by
  decide +kernel
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1635tl c1635tr (by decide +kernel) c1635tl_closed c1635tr_closed
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 1708641457
noncomputable def c1636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf330c0cf00fb03230cb03ec304c01030433c00c003cccf0cc1
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1636t⟩
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  decide +kernel
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 1900641457
noncomputable def c1637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0c10f073c1c0f0c0100c00f000f00c1
noncomputable def c1637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f30f033f0cf03f8cc3f0c803e30f830f
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1637t⟩
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tl.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tr.values = true := by
  decide +kernel
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 2476641457
noncomputable def c1638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ef0fb03230cbc3230040c100c003cc0f30c1
noncomputable def c1638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf3033f0cf3ffbffef3f83fecff8cf3
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1638t⟩
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tl.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tr.values = true := by
  decide +kernel
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 1708641577
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf320ff00c130c833c00c033000f00fc
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c03e33c83f23fc833e
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 2348641577
noncomputable def c1640tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff30fc0ff303c00c03f000f00fc
noncomputable def c1640tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcbcf20fc80f20f04c32f0c8cf2
noncomputable def c1640tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1640tll c1640tlr
noncomputable def c1640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf0fcc0cff33cffef3f83fe03f803e30fbc3e33fbffe
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1640t⟩
theorem c1640tll_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tll.values = true := by
  decide +kernel
theorem c1640tlr_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tlr.values = true := by
  decide +kernel
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1640tll c1640tlr (by decide +kernel) c1640tll_closed c1640tlr_closed
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tr.values = true := by
  decide +kernel
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 2412641577
noncomputable def c1641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcbcf20fc80f230cbc3233c80c10ff33fc03f003000f303cc3f03c1
noncomputable def c1641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf0fcc0cff33cffef3f83fe03f803e30fbc3e33fbffe
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1641t⟩
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tl.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tr.values = true := by
  decide +kernel
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 1708641597
noncomputable def c1642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c83fc030433c00c033000f00fc
noncomputable def c1642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c33e33c8ff200f80c3
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1642t⟩
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tl.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tr.values = true := by
  decide +kernel
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 2348641597
noncomputable def c1643tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff30fc0ff303c00c03f000f00fc
noncomputable def c1643tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30f8c32fff00c10f07c32
noncomputable def c1643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1643tll c1643tlr
noncomputable def c1643trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333ccffe33fbcfe0ffbffe
noncomputable def c1643trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf3fcfff3033fccf
noncomputable def c1643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1643trl c1643trr
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1643t⟩
theorem c1643tll_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tll.values = true := by
  decide +kernel
theorem c1643tlr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tlr.values = true := by
  decide +kernel
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1643tll c1643tlr (by decide +kernel) c1643tll_closed c1643tlr_closed
theorem c1643trl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643trl.values = true := by
  decide +kernel
theorem c1643trr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643trr.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1643trl c1643trr (by decide +kernel) c1643trl_closed c1643trr_closed
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 2988657217
noncomputable def c1644tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d003700df3070c133043c10c07f30000733000c03303cc00c1
noncomputable def c1644tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c8cf23ccbc320ccbf3200c83cdcf34ccd03370cdf334c32
noncomputable def c1644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1644tll c1644tlr
noncomputable def c1644trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fbcfefcfb33e3cf80fef0fb03e30fbff20fc8ff200f833e
noncomputable def c1644trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033c3c3cf0c0c33ffbffec30f0cf
noncomputable def c1644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1644trl c1644trr
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1644t⟩
theorem c1644tll_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tll.values = true := by
  decide +kernel
theorem c1644tlr_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tlr.values = true := by
  decide +kernel
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1644tll c1644tlr (by decide +kernel) c1644tll_closed c1644tlr_closed
theorem c1644trl_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644trl.values = true := by
  decide +kernel
theorem c1644trr_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644trr.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1644trl c1644trr (by decide +kernel) c1644trl_closed c1644trr_closed
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 3628657217
noncomputable def c1645tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c13fc3ff000c03f0cfc0001
noncomputable def c1645tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f340cdff0400dc0370cd
noncomputable def c1645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1645tll c1645tlr
noncomputable def c1645trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe03fb0fe33f8c3e30cbc3200fbc3e
noncomputable def c1645trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333c0f3cff8ffefffb0f3
noncomputable def c1645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1645trl c1645trr
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1645t⟩
theorem c1645tll_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tll.values = true := by
  decide +kernel
theorem c1645tlr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tlr.values = true := by
  decide +kernel
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1645tll c1645tlr (by decide +kernel) c1645tll_closed c1645tlr_closed
theorem c1645trl_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645trl.values = true := by
  decide +kernel
theorem c1645trr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645trr.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1645trl c1645trr (by decide +kernel) c1645trl_closed c1645trr_closed
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 2988665217
noncomputable def c1646tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc340cdc037cc1003430dc307f30030733000c03303cc0cc1
noncomputable def c1646tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbf320cc8f3203c803230c83cd3337ccdcf37c32
noncomputable def c1646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1646tll c1646tlr
noncomputable def c1646trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f83fe03f8f3efcf8cfe0cf8c3ef0f803e3fcbff2c0fb33e
noncomputable def c1646trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f3c3033f0c3fff80c30f0f0cf
noncomputable def c1646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1646trl c1646trr
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1646t⟩
theorem c1646tll_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tll.values = true := by
  decide +kernel
theorem c1646tlr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tlr.values = true := by
  decide +kernel
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1646tll c1646tlr (by decide +kernel) c1646tll_closed c1646tlr_closed
theorem c1646trl_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646trl.values = true := by
  decide +kernel
theorem c1646trr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646trr.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1646trl c1646trr (by decide +kernel) c1646trl_closed c1646trr_closed
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 3628665217
noncomputable def c1647tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f04ff000c03f0cfc3ff0
noncomputable def c1647tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8fcdff343cdff0400dc0373cd
noncomputable def c1647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1647tll c1647tlr
noncomputable def c1647trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec3f8cfef3fbc3ef0c803e30f80fe
noncomputable def c1647trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333f0f33ffbffe03cc0cf
noncomputable def c1647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1647trl c1647trr
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1647t⟩
theorem c1647tll_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tll.values = true := by
  decide +kernel
theorem c1647tlr_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tlr.values = true := by
  decide +kernel
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1647tll c1647tlr (by decide +kernel) c1647tll_closed c1647tlr_closed
theorem c1647trl_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647trl.values = true := by
  decide +kernel
theorem c1647trr_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647trr.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1647trl c1647trr (by decide +kernel) c1647trl_closed c1647trr_closed
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 3628673217
noncomputable def c1648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0373c13f0400d03070c100c00f0c3c03c1
noncomputable def c1648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf00cc0cfc33c0fef0c803e30fb0fe
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1648t⟩
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tl.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tr.values = true := by
  decide +kernel
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 2988697217
noncomputable def c1649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c830d03343cd0c040c100c0330000400d
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c33e030c3c30fc8ff23cc80f233c803e
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1649t⟩
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649tl.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 2988705217
noncomputable def c1650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c0c3033c03e3cc8cf20cf8c32033403200340300cc00c10c34332
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1650t⟩
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  decide +kernel
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 3628705217
noncomputable def c1651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30f803230cbc320f0400d00c03f0030700d
noncomputable def c1651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0f3033cccf0ff8ffe03f8cfef3fbffe
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1651t⟩
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tl.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tr.values = true := by
  decide +kernel
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 2604769297
noncomputable def c1652tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccf333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1652tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7fc100f703d0f073c1ff300c1c304fc1
noncomputable def c1652tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1652tll c1652tlr
noncomputable def c1652trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe33f8c3ef0f80fe30cbc32cff4ffdfff403e
noncomputable def c1652trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cccff33c3cffff80cf0ffb3fe3ffb0cf
noncomputable def c1652tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1652trl c1652trr
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1652t⟩
theorem c1652tll_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tll.values = true := by
  decide +kernel
theorem c1652tlr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tlr.values = true := by
  decide +kernel
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1652tll c1652tlr (by decide +kernel) c1652tll_closed c1652tlr_closed
theorem c1652trl_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652trl.values = true := by
  decide +kernel
theorem c1652trr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652trr.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1652trl c1652trr (by decide +kernel) c1652trl_closed c1652trr_closed
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 2604769377
noncomputable def c1653tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x4c531bcfb7a448c531bcfb7a448c53104fb7a4400089bcfb7a4403931bcfb7a440008904fb7a440393104fb7a4400000000001800000004fb76b800000bcfb76b84c53104fb7a44
noncomputable def c1653tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x27d71100000ede7d7114c6299f6f3ee80000000003201000009f6ed201000049f6f3ee8001c99f6f3ee8001c900013ee82262900013ee84c62900013ee8226299f6f3ee8
noncomputable def c1653tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 17179950824) c1653tlll c1653tllr
noncomputable def c1653tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x72631ede7dba58a631ede7dba58a6310027dba50000eede7dba501131ede7dba50000e0027dba5011310027dba50393a0000099d4c53a0000099d8c53a0000099d726310027dba5
noncomputable def c1653tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x4c531000003828c531000003828c53abcfb79ad000890000038203931000003820009abcfb79ad0393abcfb79ad0393a04fb79ad4c53a04fb79ad8c53a04fb79ad4c53abcfb79ad
noncomputable def c1653tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 661508553133) c1653tlrl c1653tlrr
noncomputable def c1653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 661424966045) c1653tll c1653tlr
noncomputable def c1653trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1c904fb78ce2262904fb78ce001c9000008ce22629000008ce4c629000008ce001c99f6f4cc6226299f6f4cc6000049f6f4ca60000404fb74b600004bcfb74b64c6299f6f4cc6
noncomputable def c1653trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x4c539bcfb75d28c539bcfb75d28c53904fb75d200099bcfb75d203939bcfb75d20009904fb75d20393904fb75d2001c9bcfb78ce22629bcfb78ce4c629bcfb78ce4c53904fb75d2
noncomputable def c1653trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1343779386390734) c1653trll c1653trlr
noncomputable def c1653trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x72631000134f68a631000134f68c531ede7d8de0000e000134f601131000134f600089ede7d8de03931ede7d8de039310027d8de4c5310027d8de8c5310027d8de4c531ede7d8de
noncomputable def c1653trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x226299f6ebd674c6299f6ebd674c62900007d47000049f6ebd67001c99f6ebd670000400007d27001c900007d47011319f6f34f6726319f6f34f68a6319f6f34f62262900007d47
noncomputable def c1653trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 62804407542) c1653trrl c1653trrr
noncomputable def c1653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 588413130974) c1653trl c1653trr
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 17179870350) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0xede7d0027dbcfb704fb79f6f30001300000), (unpackWindows 13 4 5 0x8a631726318c5314c53103931011310000e4c62922629001c9000890000400000), c1653t⟩
theorem c1653tlll_closed : every (GhostNGram.checkLocal c1653M c1653S 3) c1653tlll.values = true := by
  decide +kernel
theorem c1653tllr_closed : every (GhostNGram.checkLocal c1653M c1653S 3) c1653tllr.values = true := by
  decide +kernel
theorem c1653tll_closed : every (GhostNGram.checkLocal c1653M c1653S 3) c1653tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 17179950824) c1653tlll c1653tllr (by decide +kernel) c1653tlll_closed c1653tllr_closed
theorem c1653tlrl_closed : every (GhostNGram.checkLocal c1653M c1653S 3) c1653tlrl.values = true := by
  decide +kernel
theorem c1653tlrr_closed : every (GhostNGram.checkLocal c1653M c1653S 3) c1653tlrr.values = true := by
  decide +kernel
theorem c1653tlr_closed : every (GhostNGram.checkLocal c1653M c1653S 3) c1653tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 661508553133) c1653tlrl c1653tlrr (by decide +kernel) c1653tlrl_closed c1653tlrr_closed
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 3) c1653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 661424966045) c1653tll c1653tlr (by decide +kernel) c1653tll_closed c1653tlr_closed
theorem c1653trll_closed : every (GhostNGram.checkLocal c1653M c1653S 3) c1653trll.values = true := by
  decide +kernel
theorem c1653trlr_closed : every (GhostNGram.checkLocal c1653M c1653S 3) c1653trlr.values = true := by
  decide +kernel
theorem c1653trl_closed : every (GhostNGram.checkLocal c1653M c1653S 3) c1653trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1343779386390734) c1653trll c1653trlr (by decide +kernel) c1653trll_closed c1653trlr_closed
theorem c1653trrl_closed : every (GhostNGram.checkLocal c1653M c1653S 3) c1653trrl.values = true := by
  decide +kernel
theorem c1653trrr_closed : every (GhostNGram.checkLocal c1653M c1653S 3) c1653trrr.values = true := by
  decide +kernel
theorem c1653trr_closed : every (GhostNGram.checkLocal c1653M c1653S 3) c1653trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 62804407542) c1653trrl c1653trrr (by decide +kernel) c1653trrl_closed c1653trrr_closed
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 3) c1653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 588413130974) c1653trl c1653trr (by decide +kernel) c1653trl_closed c1653trr_closed
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 3) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 17179870350) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 2604769497
noncomputable def c1654tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ff0ffc3cf000c00f033c03f0
noncomputable def c1654tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff403dfff00c10f0703d
noncomputable def c1654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1654tll c1654tlr
noncomputable def c1654trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbc3e03f803efff4c32f0c8c3e
noncomputable def c1654trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c0cf0ff8ffefff8ccf
noncomputable def c1654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1654trl c1654trr
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1654t⟩
theorem c1654tll_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tll.values = true := by
  decide +kernel
theorem c1654tlr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tlr.values = true := by
  decide +kernel
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1654tll c1654tlr (by decide +kernel) c1654tll_closed c1654tlr_closed
theorem c1654trl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654trl.values = true := by
  decide +kernel
theorem c1654trr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654trr.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1654trl c1654trr (by decide +kernel) c1654trl_closed c1654trr_closed
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 2604769577
noncomputable def c1655tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc8040e48013ee84c52004fba17148013ee826573edeb13395cfb7ac4000000006000004fb76b801133edeb100020013ee8
noncomputable def c1655tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a620000e0b2b8827dba501120000e09c9880003828a740002674007027dba5000009f5c4404d000099d72740002674898827dba5
noncomputable def c1655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 124703233) c1655tll c1655tlr
noncomputable def c1655trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x26733edd75931480008ce5c52000233804ccfb75d6ce73dbd72b80024fb74b60009dbd729804cf6f5cae2673dbd72b80e480008ce
noncomputable def c1655trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c52001f51c0020007d270392001f51d3148007d47001c004d3d889880134f6011209f6378995827d8dece5609f637b2b880134f6
noncomputable def c1655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546787050966) c1655trl c1655trr
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x4fb3edc0098000), (unpackWindows 14 3 5 0x339c9339013395c4898800ece564cad714a629039202240020000), c1655t⟩
theorem c1655tll_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tll.values = true := by
  decide +kernel
theorem c1655tlr_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tlr.values = true := by
  decide +kernel
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 124703233) c1655tll c1655tlr (by decide +kernel) c1655tll_closed c1655tlr_closed
theorem c1655trl_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655trl.values = true := by
  decide +kernel
theorem c1655trr_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655trr.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546787050966) c1655trl c1655trr (by decide +kernel) c1655trl_closed c1655trr_closed
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
