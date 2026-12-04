import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c217M : Machine 4 := unpackMachine4 56167227
noncomputable def c217tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b9a0021cb1cd70000420749c0001080003a171714000000004000770000408000e0009c50003c571714
noncomputable def c217tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ba485c5cb1ae6a17172c939a85c5cb24e9000872c939a0021cb0ee9000872c6ba40021cb0ee6a17172c
noncomputable def c217tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1848580802348) c217tlll c217tllr
noncomputable def c217tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1dc042e511ae9457172c93a515c5cb24e6c57172c93a485c5cb0ee6c57172c6b9b15c5cb0ee9457172c
noncomputable def c217tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe00216e40002171281000115c4a05d272e2b944749c042e5100772e2b944735cb8ae5100000002281
noncomputable def c217tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1981860067652) c217tlrl c217tlrr
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1849286924076) c217tll c217tlr
noncomputable def c217trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b9a85c56e4003a1715b93b9a85c56e5ae900085b96b9a00216e64e680085b93ba400216e64e900085b9
noncomputable def c217trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ba515c56e5ae6c5715b9939b15c56e4003c5715b93ba485c56e5ae921715b993a485c56e4ee6c5715b9
noncomputable def c217trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2535810602425) c217trll c217trlr
noncomputable def c217trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x749c042e2d8077010b8b6735c042e2d8000010b89e93a515c56e400000453820000b894e080002e2b89e
noncomputable def c217trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x749cb8adb280772e2b6ca735cb8adb29cd7010b6ca735cb8ae2d9d272e2b8b601dc042db29d27010b6ca
noncomputable def c217trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31992232118) c217trrl c217trrr
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1849324672441) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023947081145) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x115c50b8ae2b021600200010000), (unpackWindows 11 3 5 0x12749ae91dd2749ce6b807749cd6b9a77340038000), c217t⟩
theorem c217tlll_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tlll.values = true := by
  decide +kernel
theorem c217tllr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tllr.values = true := by
  decide +kernel
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1848580802348) c217tlll c217tllr (by decide +kernel) c217tlll_closed c217tllr_closed
theorem c217tlrl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tlrl.values = true := by
  decide +kernel
theorem c217tlrr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tlrr.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1981860067652) c217tlrl c217tlrr (by decide +kernel) c217tlrl_closed c217tlrr_closed
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1849286924076) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trll_closed : every (GhostNGram.checkLocal c217M c217S 2) c217trll.values = true := by
  decide +kernel
theorem c217trlr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217trlr.values = true := by
  decide +kernel
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2535810602425) c217trll c217trlr (by decide +kernel) c217trll_closed c217trlr_closed
theorem c217trrl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217trrl.values = true := by
  decide +kernel
theorem c217trrr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217trrr.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31992232118) c217trrl c217trrr (by decide +kernel) c217trrl_closed c217trrr_closed
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1849324672441) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 2) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023947081145) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 126567227
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3103c80fe30300cc00030000030031
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 190575227
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0cd03c80fe303003100030000030c31
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 190583227
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0cd03c80fe00c4c310003000303000d
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 190591227
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c300f803203c80fe003403130c4c00000300030300cd
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 190615227
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83c30334c313cc40f23c330c030303000003000cc00031
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 190623227
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83c303343313cc40f200c4c0c3c333000003000c300c31
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 190631227
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4cc03030f0ccc00f00000300030030c0
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30cc80f203f80cd3cc400d0c34032
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 190655227
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f40f203f803100030003030c31
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 190695227
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c333c030330c00003000cc003c0
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f80fd30c43313cc43fd
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 190703227
noncomputable def c227tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x79014da6493e40536991f2a000a934a49e002a4d0f2a000a934a4a8002a4d254900005283c9e002a4d0003800291400000000400079000050893e400014a1f27800a934
noncomputable def c227tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f2a29b996ca4a8a6e65b2927a9b996c3c9ea6e65b1f27a9b996c3ca8a6e65b24f96f3ba649525bcee992549373ba6401e4dcee9924f9373ba6401e5bcee990003a9b996c
noncomputable def c227tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2562217794148) c227tlll c227tllr
noncomputable def c227tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f27a9b9dc1a49ea6e7704003a9b9dc10000a6e76840006779da13c9ea6e7705f2a677996ca4a99de65b2927e77996c3c9f9de65b1f27e77996c3ca99de65b00000002281
noncomputable def c227tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f27800a6c9a49e0029b24003800a6c97ca99de770692a6779dc13c9e0029b25f27e779dc1a49f9de7704003e779dc17ca8a6e770692a29b9dc13c9f9de7704f2a6779dc1
noncomputable def c227tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1042110193089) c227tlrl c227tlrr
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1048025452) c227tll c227tlr
noncomputable def c227trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x786f3bcdd93e1bcef376548373bcdd01e0dcef3764f8373bcdd0011bcef3764f8014dcdd95200537374004014dcdd7ca80029b2692a000a6c901e00537374004373bcdd
noncomputable def c227trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2549373bbbe01e5bceeef8079373bbbe93e40536efa549014dbbe93e4dceeef8000373bb9e0001bceee780006f3b38200000114e08000373b38200000536e78079014dbbe
noncomputable def c227trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2562064628957) c227trll c227trlr
noncomputable def c227trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6777403000ea6de12e5496f3b7d201e5bcedf4a4f96f3b7d20000a6dd00c079373b7d293e4dcedf4a4f9014d7d29525bceeef8079014d7d295240535f4a549373b7d2
noncomputable def c227trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7ca99dde12e92a677784b7c9f9dde12e927e77784b3ca99dde12e92a29b784b000f9dde12cf2a29b784b7c9ea6de12e927a9b784b7ca8a6de12cf27e77784b
noncomputable def c227trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1041439094859) c227trrl c227trrr
noncomputable def c227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540858227646) c227trl c227trr
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1042066482889) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xde76dcef3bca9b9029a00280010000), (unpackWindows 11 3 5 0x14951f2a1e54952527c8079524f7c9e793c0038000), c227t⟩
theorem c227tlll_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tlll.values = true := by
  decide +kernel
theorem c227tllr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tllr.values = true := by
  decide +kernel
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2562217794148) c227tlll c227tllr (by decide +kernel) c227tlll_closed c227tllr_closed
theorem c227tlrl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tlrl.values = true := by
  decide +kernel
theorem c227tlrr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tlrr.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1042110193089) c227tlrl c227tlrr (by decide +kernel) c227tlrl_closed c227tlrr_closed
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1048025452) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227trll_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trll.values = true := by
  decide +kernel
theorem c227trlr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trlr.values = true := by
  decide +kernel
theorem c227trl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2562064628957) c227trll c227trlr (by decide +kernel) c227trll_closed c227trlr_closed
theorem c227trrl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trrl.values = true := by
  decide +kernel
theorem c227trrr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trrr.values = true := by
  decide +kernel
theorem c227trr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1041439094859) c227trrl c227trrr (by decide +kernel) c227trrl_closed c227trrr_closed
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540858227646) c227trl c227trr (by decide +kernel) c227trl_closed c227trr_closed
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1042066482889) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 190719227
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f40f203f803100030003030c31
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 254567227
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f803100030003030c31
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 7998567227
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0cf03c8c313cc40fe3c330c030303000003000cc00031
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 9278567227
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0cf03c83313cc40fe00c4c0c3c333000003000c300c31
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 14398567227
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c80fe0f0c03100030003030c31
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 16958567227
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03f83c300c4c31000300030300f2
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 20798567227
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c333c030330c00003000cc003c0
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0f230c43313cc40fe
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 22078567227
noncomputable def c235tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x79014dd5c93e40537571f2d000a934d49e002a4d0f2d000a934d4b4002a4d25a900005283c9e002a4d0003800291400000000400079000050893e400014a1f27800a934
noncomputable def c235tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f2d29b7964d4b4a6de593527a9b79643c9ea6de591f27a9b79643cb4a6de5924f966f9d5c96a59be75725a936f9d5c01e4dbe75724f936f9d5c01e59be7570003a9b7964
noncomputable def c235tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2587987598684) c235tlll c235tllr
noncomputable def c235tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f27a9b7cc1d49ea6df304003a9b7cc10000a6df2840005f37ca13c9ea6df305f2d5f37964d4b57cde593527df379643c9f7cde591f27df379643cb57cde5900000002281
noncomputable def c235tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f27800a6c9d49e0029b24003800a6c97cb57cdf30752d5f37cc13c9e0029b25f27df37cc1d49f7cdf304003df37cc17cb4a6df30752d29b7cc13c9f7cdf304f2d5f37cc1
noncomputable def c235tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1042915491009) c235tlrl c235tlrr
noncomputable def c235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1039366500) c235tll c235tlr
noncomputable def c235trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7936f9abe93e4dbe6afa4f9014dabe00019be6a78079014dabe96a40536af800066f938200000536a7800000453827cb40029b2752d000a6c90000dbe4e0800036f9a9e
noncomputable def c235trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x25a966f97ea0000a6d500c07966f97ea93e4dbe5faa5a936f97ea93e59be5faa4f9014d7ea96a40535faa5a966f9abe01e59be6afa4f966f9abe01e40535fa807936f97ea
noncomputable def c235trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2588043877054) c235trll c235trlr
noncomputable def c235trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf2d5f3584b7cb57cd612df27df3584b000f7cd612cf27df3584bd49f7cd612cf2d29b584b7cb4a6d612df27a9b584b000ea6d612cf27a9b584bd49ea6d612f52d29b584b
noncomputable def c235trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x93e19be6f5e5a866f9bd796a0dbe6f5c00466f9bd701e19be6f5c00436f9bd701e0dbe6f5e4f8014dbd700100536f5c078014dbd796a00536f5e4f836f9bd7
noncomputable def c235trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3654311696459) c235trrl c235trrr
noncomputable def c235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99832835) c235trl c235trr
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1042871789257) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcdf2dbe6f9ba9b7029a00280010000), (unpackWindows 11 3 5 0x1a969f2d1e5a96a527c80796a4f7c9e793c0038000), c235t⟩
theorem c235tlll_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tlll.values = true := by
  decide +kernel
theorem c235tllr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tllr.values = true := by
  decide +kernel
theorem c235tll_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2587987598684) c235tlll c235tllr (by decide +kernel) c235tlll_closed c235tllr_closed
theorem c235tlrl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tlrl.values = true := by
  decide +kernel
theorem c235tlrr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tlrr.values = true := by
  decide +kernel
theorem c235tlr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1042915491009) c235tlrl c235tlrr (by decide +kernel) c235tlrl_closed c235tlrr_closed
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1039366500) c235tll c235tlr (by decide +kernel) c235tll_closed c235tlr_closed
theorem c235trll_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trll.values = true := by
  decide +kernel
theorem c235trlr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trlr.values = true := by
  decide +kernel
theorem c235trl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2588043877054) c235trll c235trlr (by decide +kernel) c235trll_closed c235trlr_closed
theorem c235trrl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trrl.values = true := by
  decide +kernel
theorem c235trrr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trrr.values = true := by
  decide +kernel
theorem c235trr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3654311696459) c235trrl c235trrr (by decide +kernel) c235trrl_closed c235trrr_closed
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99832835) c235trl c235trr (by decide +kernel) c235trl_closed c235trr_closed
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1042871789257) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 446567227
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83c33cc403130c40f230330c0cf003000003000cc00f0c
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 510567227
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83c33cc4c310cc40f23c333c030333000003000c300031
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 574575227
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30303c0cf00fc003030c00003000cc00cc0
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30cc80f203f8f3100c4c310cc430d
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 574599227
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c0f20c3433203f8c0c00c4cc000030003f00c31
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 574615227
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30333c03f030c00003000cc00cc0
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f830d00c4c313cc4332
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 574623227
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30333c03f030c00003000cc00cc0
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f830d00c4c313cc4332
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 574631227
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3030cc0cf00fc0cc00f00000300030030c0
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c33203c80fe003430d00c4c313cc4032
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 574639227
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c30cc0cf00fc0cc00f00000300030030c0
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f203f80030c3403230c4f310034332
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 574655227
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83c30cf433203c8c0c00c4cc000030003f00c31
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 574663227
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303f83fe0cc8ff10cf40f230c4c0c00c4cc000030003f00cf1
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 574679227
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4fc03030f0cc300cc00003000cc033c0
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c0c3330c3c303c833e3cc433d0cc80fe
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 574695227
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c33033c03f000c00003000cc030c0
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30cc80f203f8f3100c4c310cc433d
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 574711227
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30333c03f030c00003000cc00cc0
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f833d00c4c313cc4332
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 574719227
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccf00fc030330c00003000cc00cc0
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe030c33230c4f310cf40f2
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 638567227
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3000c30303c8c313cc40fe3c333c030333000003000c300031
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 8446567227
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf030f00c33030c00c33c03cf000c0300f0033003cc00f00000000c0000c000c30030f00
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf0c3f803f30c3c8fc31003c800fe330c4f031030c4c0310c33000310c0c43c31
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64524) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 4 3 2 0x3c3300), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 2) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64524) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 9726567227
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc430cc0f3303f0c3c030cf0c3fc30c00c30f03c3c0f00000000c0000c000c0f00300c
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c3cfe00fcc30fe0f3c800fe033f830f23fcc400f233cc430313c0c40f310fcc40cf2
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 21246567227
noncomputable def c253tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fc030f03c3c003f03c0000000300003000303c0
noncomputable def c253tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3303f0c3fc30f00cf3f00c00c0c030cf0c
noncomputable def c253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53184) c253tll c253tlr
noncomputable def c253trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf233cc43f313fcc4f031000c4c0310c0c40f31
noncomputable def c253trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc3cfe00fcc30fe033c83cf2003f80cfe
noncomputable def c253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c253trl c253trr
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c253t⟩
theorem c253tll_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tll.values = true := by
  decide +kernel
theorem c253tlr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tlr.values = true := by
  decide +kernel
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53184) c253tll c253tlr (by decide +kernel) c253tll_closed c253tlr_closed
theorem c253trl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trl.values = true := by
  decide +kernel
theorem c253trr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trr.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c253trl c253trr (by decide +kernel) c253trl_closed c253trr_closed
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 2) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 22526567227
noncomputable def c254tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x96ac002a4d009b000a934946c002a4d2517800a934d5a400014a0097800a934969e002a4d136900005288be400014a34f90000528000edae6450000000010001e4000142000380029144be400014a23690000528
noncomputable def c254tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f28d72db5400135cb6d50f28d72db547cb40536d52d28814db543cb40536d52d2d014db543ca20536d525ab36b993400120536d5009b36b9934945edae64d25a7b6b9934946cdae64d1f28814db54
noncomputable def c254tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40725354804) c254tlll c254tllr
noncomputable def c254tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8da596d75934f965b5d644da596d75912f965b5d64d5a4a6d759007965b5d648be596d759136929b5d648be4a6d75934f929b5d6401e4a6d7590f2d572db547cb55cb6d52d2d572db544be4a6d759236929b5d64
noncomputable def c254tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x251b36b96c9969edae5b2409b36b96c9025edae5b265ab000a6c9000edae5b26517b6b96c9026c0029b26517800a6c9969e0029b24003800a6c900000008a0400036b9281025e0029b2651b000a6c9
noncomputable def c254tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3670424640868) c254tlrl c254tlrr
noncomputable def c254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3103339502420) c254tll c254tlr
noncomputable def c254trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3cb55cb6af9f28d72dabeb4a35cb6af8004d72dabe7cb40536afad2d014dabe3ca35cb6afad28814dabe3ca20536af9f28814dabe00015cb6a78000004538200015c94e08000014da9e00120536af8f2d014dabe
noncomputable def c254trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d2d572d7da3cb55cb5f69f2d572d7da7ca35cb5f68004d72d7da3ca35cb5f6ad28d72d7da7cb40535f6ad28814d7da3cb40535f68f28814d7dab4b55cb6af8004814d7da7ca20535f6ad2d014d7da
noncomputable def c254trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2142474787518) c254trll c254trlr
noncomputable def c254trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x136965b5cc78be596d731f4f965b5cc701e596d731e36929b5cc7d5a4a6d731d2f965b5cc7d3e4a6d731d2f929b5cc78be4a6d731c00065b5ca7000196d520c00029b5ca701e4a6d731d36929b5cc7
noncomputable def c254trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x356965b58eb4da596d63ae36965b58eb8be596d63ac07965b58eb4be596d63af4f965b58eb8da4a6d63af4f929b58eb4da4a6d63ad2f929b58ebd5a596d731c07929b58eb8be4a6d63af56929b58eb
noncomputable def c254trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2433474059463) c254trrl c254trrr
noncomputable def c254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43734147) c254trl c254trr
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2588580484809) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6d7396d54dad72d029a00280010000), (unpackWindows 22 3 5 0x2d2d3e5a3cb52d5a51b0136d5a51b4936969f28be497c80795a517ca279465a7ca2f025e00240038000), c254t⟩
theorem c254tlll_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tlll.values = true := by
  decide +kernel
theorem c254tllr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tllr.values = true := by
  decide +kernel
theorem c254tll_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40725354804) c254tlll c254tllr (by decide +kernel) c254tlll_closed c254tllr_closed
theorem c254tlrl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tlrl.values = true := by
  decide +kernel
theorem c254tlrr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tlrr.values = true := by
  decide +kernel
theorem c254tlr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3670424640868) c254tlrl c254tlrr (by decide +kernel) c254tlrl_closed c254tlrr_closed
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3103339502420) c254tll c254tlr (by decide +kernel) c254tll_closed c254tlr_closed
theorem c254trll_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trll.values = true := by
  decide +kernel
theorem c254trlr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trlr.values = true := by
  decide +kernel
theorem c254trl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2142474787518) c254trll c254trlr (by decide +kernel) c254trll_closed c254trlr_closed
theorem c254trrl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trrl.values = true := by
  decide +kernel
theorem c254trrr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trrr.values = true := by
  decide +kernel
theorem c254trr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2433474059463) c254trrl c254trrr (by decide +kernel) c254trrl_closed c254trrr_closed
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43734147) c254trl c254trr (by decide +kernel) c254trl_closed c254trr_closed
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2588580484809) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 830583227
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc334f0cdcc0c4c00df00340031c00c4300c00000c000cc0303031
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcc03f30cfcf33f3003f8c0fe003c8c0f2f03cbc0fe
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 2) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 830591227
noncomputable def c256tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3031cc0300031c00c7300000000c0000c000300c
noncomputable def c256tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x320c33730cdfc334f00d00037000df0037f00d
noncomputable def c256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c256tll c256tlr
noncomputable def c256trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fef00f800fec03fbc0f2f00c800f2c03c8c03e
noncomputable def c256trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcfc3f33cfcc03f3cc3ccf0f3fc3cf03f3
noncomputable def c256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c256trl c256trr
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c256t⟩
theorem c256tll_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tll.values = true := by
  decide +kernel
theorem c256tlr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tlr.values = true := by
  decide +kernel
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c256tll c256tlr (by decide +kernel) c256tll_closed c256tlr_closed
theorem c256trl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256trl.values = true := by
  decide +kernel
theorem c256trr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256trr.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c256trl c256trr (by decide +kernel) c256trl_closed c256trr_closed
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 2) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 830615227
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0f203f8f3130c43313334f0c303030c0300000c003300c300031
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 830623227
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83f33334f310c340f200c4c0c3c333000003000c300c31
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 830631227
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313c3003130c70c00003000cc00c0c
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe03cc03e3c34ccd03c833e
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 830695227
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83f330c4cfd03c80cc0f3000c00030003030031
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 830703227
noncomputable def c261tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9528002a4d29490000528951e002a4d0003b73b914000000004000790000508000e000a4528f90000528
noncomputable def c261tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e4a6e69b1f2a676da64a4a99db699292a014da649528dcee4d0f2a014da647ca80536990f2a676da64
noncomputable def c261tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2561871690036) c261tlll c261tllr
noncomputable def c261tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1b6e7694000373b2810000a6e76969496db9a6ca524a6e69b00796db9a6ca3e5b6e69b00000002281
noncomputable def c261tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x95280029b24003800a6c9951e0029b268f96db9dc5a3e4a6e771694929b9dc501e5b6e77169496db9dc5
noncomputable def c261tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32524443077) c261tlrl c261tlrr
noncomputable def c261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2815663250028) c261tll c261tlr
noncomputable def c261trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ca39db7376928814dcdd00139db7374f28814dcdd951edcedb2654a373b6c900120537375f28814dcdd
noncomputable def c261trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa4a80536ef8f2a014dbbe7ca80536ef8000014db9ea4a39db7374000004538200019d94e08000676db9e
noncomputable def c261trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2141283867869) c261trll c261trlr
noncomputable def c261trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa525b6de34c0796db78d3a3e5b6de34e8f929b78d30001b6dd20c07929b78d3a524a6de34e92a676d7d23ca99db5f49f2a676d7d27ca80535f49f2a676dbbea4a99db6ef8f2a014d7d2a4a80535f4800029b7483
noncomputable def c261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1042174892990) c261trl c261trr
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 997439177) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6e77b6e54dce76d029a00280010000), (unpackWindows 10 3 5 0x254a52547ca8795294951f201e52a3c0038000), c261t⟩
theorem c261tlll_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tlll.values = true := by
  decide +kernel
theorem c261tllr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tllr.values = true := by
  decide +kernel
theorem c261tll_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2561871690036) c261tlll c261tllr (by decide +kernel) c261tlll_closed c261tllr_closed
theorem c261tlrl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tlrl.values = true := by
  decide +kernel
theorem c261tlrr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tlrr.values = true := by
  decide +kernel
theorem c261tlr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32524443077) c261tlrl c261tlrr (by decide +kernel) c261tlrl_closed c261tlrr_closed
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2815663250028) c261tll c261tlr (by decide +kernel) c261tll_closed c261tlr_closed
theorem c261trll_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trll.values = true := by
  decide +kernel
theorem c261trlr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trlr.values = true := by
  decide +kernel
theorem c261trl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2141283867869) c261trll c261trlr (by decide +kernel) c261trll_closed c261trlr_closed
theorem c261trr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trr.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1042174892990) c261trl c261trr (by decide +kernel) c261trl_closed c261trr_closed
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 997439177) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 830711227
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fccffd03c80fe00c4c3100030003030cfd
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 8574567227
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c333c0303330000030000c030c0
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffe0fcc0fe30c4f3103c8cfe
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 9854567227
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c330c00003000cc033c0
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffe0fcc0fe0cc4f3103c8cfe
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 21374567227
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31cf00c0c3c330c00003000cc003c0
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe0fcc0fe0cc4f3103c8cfe
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 22654567227
noncomputable def c266tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x972c002a4d39690000528971e002a4d0003b73b914000000004000790000508000e000a4538f90000528
noncomputable def c266tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e4a6e79b1f2e676db64b4b99db6d92d2e014db64972cdcee4d0f2e014db647cb80536d90f2e676db64
noncomputable def c266tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2596231428404) c266tlll c266tllr
noncomputable def c266tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x971e0029b24000373b281000e0029b279696db9e6ce5a4a6e79b00796db9e6ce3e5b6e79b00000002281
noncomputable def c266tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3cb80536af8000014da9e00019db6a780000045382000edcedb265c7b73b6c9972cdcedb240006765382
noncomputable def c266tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2597113079497) c266tlrl c266tlrr
noncomputable def c266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3915174878828) c266tll c266tlr
noncomputable def c266trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb4a20537358f28814dcd67ca2053735ad2e676dabeb4b80536af8f2e676dabe7cb99db6af8004814dcd6
noncomputable def c266trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7cb99db5f6ad2e014d7da3cb99db5f68f2e014d7da3ca39db7359f28e76dcd6b4a39db7359f2e014d7da
noncomputable def c266trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1316412630) c266trll c266trlr
noncomputable def c266trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe5a5b6d63cc0796db58f3e3e5b6d63cf8f929b58f3e5a5b6e771c07929b58f3e5a4a6d63cc0796db9dc7e3e4a6e771f96929b9dc70001b6e769c00029b54830001b6d520c00029b9da701e4a6e771f8f96db9dc7
noncomputable def c266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3104832935898) c266trl c266trr
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2142653176510) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6e77b6e54dce76d029a00280010000), (unpackWindows 10 3 5 0x2d2e3e5c3cb92e5b96971f201e52e3c0038000), c266t⟩
theorem c266tlll_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tlll.values = true := by
  decide +kernel
theorem c266tllr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tllr.values = true := by
  decide +kernel
theorem c266tll_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2596231428404) c266tlll c266tllr (by decide +kernel) c266tlll_closed c266tllr_closed
theorem c266tlrl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tlrl.values = true := by
  decide +kernel
theorem c266tlrr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tlrr.values = true := by
  decide +kernel
theorem c266tlr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2597113079497) c266tlrl c266tlrr (by decide +kernel) c266tlrl_closed c266tlrr_closed
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3915174878828) c266tll c266tlr (by decide +kernel) c266tll_closed c266tlr_closed
theorem c266trll_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trll.values = true := by
  decide +kernel
theorem c266trlr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trlr.values = true := by
  decide +kernel
theorem c266trl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1316412630) c266trll c266trlr (by decide +kernel) c266trll_closed c266trlr_closed
theorem c266trr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trr.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3104832935898) c266trl c266trr (by decide +kernel) c266trl_closed c266trr_closed
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2142653176510) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 8638567227
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0fe0fccf3130c433103c8f0c303030c0300000c003300c300031
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 11198567227
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313c3003130c70c00003000cc00c0c
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0f3c3c0f300f833e03f83f3
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 15038567227
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf2f0c703130c40f2f333c0c333300c00030003030031
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff3fcc3f3cfcccfe03fb0fef3fbff3
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 17598567227
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3e03f83f300c4c31000300030300f2
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 21438567227
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcccff30c40f203f80cc0f3000c00030003030031
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 1086567227
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303c80fe0cc403130c4f3130303c0cf033000003000c300f0c
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 1150567227
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x258b36b1934c3e4a6d711258b000a934c5a400014a2587800a934961edac64d007929b5c2401e516d70900038002914000000004000790000508000edaa64530f90000528
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2587800a6c9962c0029b2400036a9281b4b158b6d500000002281000e0029b26d2c014db543cb158b6d50f2c014db54c3e516d711316945b5c447cb00536d51f2c562db54
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3395483819076) c273tll c273tlr
noncomputable def c273trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d2c562dabe3cb00535f68f2c562dabe7cb00536afad2c014dabe7cb158b6af8000014da9e000158b6a780000045382961edac5b2658b36b16c900015494e08f2c014dabe
noncomputable def c273trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc3e516d638f16945b58e3c3e4a6d638f16929b58e301e516d638c00029b5483000116d520df2c562d7dab4b00535f68f2c562d7dab4b158b5f6807929b58e3
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2142116304858) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996873929) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x45b5536adac6b16814d0014daa40010000), (unpackWindows 10 3 5 0x2d2c3e583cb12c5b16961f201e52c3c0038000), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3395483819076) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trl.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trr.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2142116304858) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996873929) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
