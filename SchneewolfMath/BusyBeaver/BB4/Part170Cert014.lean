import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c1045M : Machine 4 := unpackMachine4 4365765537
noncomputable def c1045tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca040003de3281000a6959f500541a56cb00151295b2c0002ca567d4015069432c000000d6794015003432c00001acf1800000000060000059ef18000012b3de500544a50cb0
noncomputable def c1045tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a18694aca8a864a52b2a016b294ac8805a80d2b22016a694ac88a8600d2b2a000b2b3d038002d9ef40e000a6b3d038002cad9aa1000a6866a84002ca19aa1000a00010380028006b22
noncomputable def c1045tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94253697) c1045tll c1045tlr
noncomputable def c1045trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1506b3d8fc0544acf63f016b295919805aca50466016a69591980540000303016a0341198a861a5285a2a19294a168a86000685a2a1869594f8a864a5653e2a18034a16805a9a50466
noncomputable def c1045trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb544a5295b4315294a56cb541a5295b2d50034a56d0c500d295b4314694a56cb541a529432d51294a50cb540006943015069598fc0544a5663f2d50034a50d0c5000695b
noncomputable def c1045tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22549456447) c1045trl c1045trr
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723165996350) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x252b1a5601ad2948d2900d294a069400684acf359f67bc0030000), (unpackWindows 5 3 5 0xb52a1802a00028000), c1045t⟩
theorem c1045tll_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tll.values = true := by
  decide +kernel
theorem c1045tlr_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tlr.values = true := by
  decide +kernel
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94253697) c1045tll c1045tlr (by decide +kernel) c1045tll_closed c1045tlr_closed
theorem c1045trl_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045trl.values = true := by
  decide +kernel
theorem c1045trr_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045trr.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22549456447) c1045trl c1045trr (by decide +kernel) c1045trl_closed c1045trr_closed
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723165996350) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 9485765537
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf008f020fc4f3103c4c0203f0c3c3cf03f000c00f000f0c31
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03f0c3cf0f30fc00ccce3f38c0ef30bfc23c3b303
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 10765765537
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc0e333b00303c43f100c00f000f0c02
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 12045765537
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300f00f000cc0e333b00330083f1000803c00c00f003c400e
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 22285765537
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf103c4cf13ff3cfc0ff3ffc03f0c3cf0f03f000c00f000f0cfc
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc00cfceff3b03f3338c0ef038c023fc7ff1f00bcce
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 23565765537
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c083f1300833c00c00f000f00f1
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff0c3c0ff0033038f0e333b303
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 24845765537
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e30083023c080f100c00f000f03f1
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fc30ccc3c0ff3033c38ccec00c0c3
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 525765557
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303b00303c403000f0c02
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 525765577
noncomputable def c1053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f0c33038f0ec00cc023c0803c00c033003c40c2
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  decide +kernel
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 525765597
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c33c3b003cc0c3023c080f100c003c3008c0e
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 525973217
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303b003003403003c4c02
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 525997217
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033008c0e000c00d00c003103c4002
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 3086053217
noncomputable def c1057tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1468ca04b3502cdcb89cd40b372e000000032812cd403372e273500cdcb800000000600000228d180015403372e005502cdcb8
noncomputable def c1057tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a9c0019b14059d9b99a92ce766e66a6739d9b99a92ce666e66a673999b99a99a9c000226400299b99a9016666e66a4002d9b99a9
noncomputable def c1057tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1132181) c1057tll c1057tlr
noncomputable def c1057trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1660335598002a28d50e53a20002c880028008a2a9a9c00023654e880003022a9c0059b166a700166c52a9c0022344002800050e
noncomputable def c1057trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9cd40059cde735000673701540451cdcb3500167379ce60b3559805500004039ce6033559805982cd5662ce60b35598b350006737
noncomputable def c1057tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771350123878) c1057trl c1057trr
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656168863429) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2c0450166a28d019a00200030000), (unpackWindows 10 3 5 0x2739967301673538aa74e6a2cd402a80028000), c1057t⟩
theorem c1057tll_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tll.values = true := by
  decide +kernel
theorem c1057tlr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tlr.values = true := by
  decide +kernel
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1132181) c1057tll c1057tlr (by decide +kernel) c1057tll_closed c1057tlr_closed
theorem c1057trl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057trl.values = true := by
  decide +kernel
theorem c1057trr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057trr.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771350123878) c1057trl c1057trr (by decide +kernel) c1057trl_closed c1057trr_closed
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656168863429) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 4366053217
noncomputable def c1058tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x188a99cb8a06218672e282a8619cb8a02a2a672e28000299cb8a0000000006000002e2b1800000692c600a8619cb8a0
noncomputable def c1058tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca0588aae2b8a0aa2ab8ae282a862e2b8a0000ab8ae280a862e2b8a06218b8ae280a8aae2b8a0
noncomputable def c1058tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2923423381664) c1058tlll c1058tllr
noncomputable def c1058tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x150e5c6ac50c400ceab14550033aac400000d25950001258ca040003971595000115c565405400ceab1
noncomputable def c1058tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x150e5c57550c400ce5d5455003397551544571ab14550e5c6ac40544571ab1431115c6ac405400ce5d5
noncomputable def c1058tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152185211569) c1058tlrl c1058tlrr
noncomputable def c1058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72757889) c1058tll c1058tlr
noncomputable def c1058trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1886000673a000ab8ad0380029a4b40e000a001a48915445715d54550e5c575405445715d5431115c5754002800040e
noncomputable def c1058trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x622a672d11aa8619cb4462a2a672d118a8619cb4462a2a0019ce988a800673aaa2a0019ce988619cb446
noncomputable def c1058trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2922188400442) c1058trll c1058trlr
noncomputable def c1058trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1500000c0ea8aae2b4462a180019d28a8aae2b4462a18b8ad1198862e2b446aa18b8ad11988aae2b446
noncomputable def c1058trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15003498bd0c4457162f455115c58bd154397162f455003398bc054397162f4310e5c58bc054457162f
noncomputable def c1058trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152125822511) c1058trrl c1058trrr
noncomputable def c1058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2923423380550) c1058trl c1058trr
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152185210325) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xd28ae2e5c40671a4b5c56672c0030000), (unpackWindows 11 3 5 0x1545588a9515aa18c430a8622a8431002a00028000), c1058t⟩
theorem c1058tlll_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlll.values = true := by
  decide +kernel
theorem c1058tllr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tllr.values = true := by
  decide +kernel
theorem c1058tll_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2923423381664) c1058tlll c1058tllr (by decide +kernel) c1058tlll_closed c1058tllr_closed
theorem c1058tlrl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlrl.values = true := by
  decide +kernel
theorem c1058tlrr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlrr.values = true := by
  decide +kernel
theorem c1058tlr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152185211569) c1058tlrl c1058tlrr (by decide +kernel) c1058tlrl_closed c1058tlrr_closed
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72757889) c1058tll c1058tlr (by decide +kernel) c1058tll_closed c1058tlr_closed
theorem c1058trll_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trll.values = true := by
  decide +kernel
theorem c1058trlr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trlr.values = true := by
  decide +kernel
theorem c1058trl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2922188400442) c1058trll c1058trlr (by decide +kernel) c1058trll_closed c1058trlr_closed
theorem c1058trrl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trrl.values = true := by
  decide +kernel
theorem c1058trrr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trrr.values = true := by
  decide +kernel
theorem c1058trr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152125822511) c1058trrl c1058trrr (by decide +kernel) c1058trrl_closed c1058trrr_closed
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2923423380550) c1058trl c1058trr (by decide +kernel) c1058trl_closed c1058trr_closed
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152185210325) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 8206053217
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc023c083f100f40fd03c03f000c0c303cc00f1
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3c3c03f30fc00f3033c38cce3f3b0c3
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 10766053217
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc0e333b0030fc403d00c00f003c4c02
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 12046053217
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fc00cc03333800e303800300083f100f403100c00f003c4c02
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 17166053217
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffd00ff4c3fd000f403f103fc4c03dcffc00ff00ffc030f0000c000f0cc3c000f1
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff303fcc3ff3000c3fcecff38c03f0cf3830cecc338300e0c00b3002cc03b33ce
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 21006053217
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f10fc43f000c00f033c0ff0
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcfce3008c0e333b003
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 23566053217
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0833d30083f100c00f003c403d
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff0c3c0ff0033038f0e333b303
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 24846053217
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038c020c08f0203c43f100c00f000c403d
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fc30ccc3c0ff3033c38ccec00c0c3
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 526061217
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303b00300f403003c4c02
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 526069217
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c33c38cc2303b0033c0833d30080f100c033100f40c2
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 526077217
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30f0033038f0ecc0cc020c080f100c003100f4f02
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 8206245217
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc00c00f300803003c4c0e
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 9486245217
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303b00303c403000c4c02
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 14606293217
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03fc00cc0e3c3b30330080f1033433000c0c303cc0f02
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 14606381217
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4f3f1fcfc400fd003c403f1000c03030cc0c033f1
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f3000c003f300fcf0ce0c008300e0c33bf0ce
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 14606389217
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20008c023c080f100c0c303cc00fd
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0c3cf0c3033c38003c00f303
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 14606397217
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf020008c020c080f100c0c303cc00fd
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c3cf0f3033c38003c00f0c3
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 21006261217
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc00c03f30383cd3008cce00340f10fc4cf000c00f000c40cd
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 21006269217
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccce30380cec00c3f10f34cf000c00f003c4c02
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 21006277217
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0203c43f10f343f000c00f033c0ff0
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3338fcec00f03f
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 21006293217
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0230383f10f34c0233c0ff000c033003c00f1
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc03fc0ff33fcc0f0c33338fcec00f3c3
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 21006301217
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc23038f020f34c02330833103c4cf000c00f03fc03f1
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff0c3cf0f0033338fcecc0c03f
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 21006309217
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08c0e0008c020c080f10fc4cf000c00f03fc03cd
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff00ff03fccff303c30c0033338fcec00f3c3
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 21006317217
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0008c023c080f10fc4cf000c00f03fc03cd
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff00ff03fccff303c30f0033f380030c0f3c3
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 21006349217
noncomputable def c1082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f3038ccec00c3f10ff4cf000c00f003c4c02
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1082t⟩
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  decide +kernel
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 21006373217
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40f10fc43f000c00f033c0ff0
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3ff0033038cce3f3803f
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 21006381217
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3ff0033338fce00fcc020fc43fd3fc003003c0cf003c4c0e
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 21006389217
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c38f020008c020f080f10fc4cf000c00f03fc03fd
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff00ff03fccff303c30f0033f380030c0f3c3
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 21006397217
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c383020008c023c080f10fc4cf000c00f03fc03fd
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff00ff03fccff0c30f0f0033f38003cc0f3c3
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 22286245217
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc00c03f300803003c4c0e
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 526613257
noncomputable def c1088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc3230380f100c3c300c30ccd
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1088t⟩
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  decide +kernel
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 526613277
noncomputable def c1089tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1723b3f74005ceecfdd00427bdd9ea000059f67c09ab2000f74005c8000da0042601d9ea00000376814000000006026a380001800000fdda0501098f767a8
noncomputable def c1089tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x86ecfb4d000a006ed940003ecf28184d4000ec740080ecfb4d04263b3d5b0109eecf56c9ab23def7426acef7bdd0042600015b00000003281
noncomputable def c1089tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2657645739472) c1089tll c1089tlr
noncomputable def c1089trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x21356f74cb284d401d98fa1350074cb2000b67d32ca1350f74cb284d40000e08002800060e000b67eed961350f7bb6584d5bdeed940028008cb2
noncomputable def c1089trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26a60f7ba5b9a99bdee96c0560ecfa5b0159bb3e96e6a6007ba5b002167ee768056000040384d43dd98fa1356f7663e0020006e76a6a60003a5b
noncomputable def c1089tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 765421118) c1089trl c1089trr
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2281970318181) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6f7b1ef767ec03d801bdeec3ddacfb0076dd9e3b3c0018000), (unpackWindows 5 3 5 0x213002109a80028000), c1089t⟩
theorem c1089tll_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tll.values = true := by
  decide +kernel
theorem c1089tlr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tlr.values = true := by
  decide +kernel
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2657645739472) c1089tll c1089tlr (by decide +kernel) c1089tll_closed c1089tlr_closed
theorem c1089trl_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089trl.values = true := by
  decide +kernel
theorem c1089trr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089trr.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 765421118) c1089trl c1089trr (by decide +kernel) c1089trl_closed c1089trr_closed
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2281970318181) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 526613297
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cdffc030c03c4cf0f3c033000c3c30fcc0ff0
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3cf0f303030f0c33038f0e30c83323ccb003
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 526613337
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333430c03c7cf000c3c30fcc3ff0
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf0e30c8f32303b003
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 526613357
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0c3003103c7cf000c3c30fcc3ff0
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf0e30c8f32303b003
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 526613377
noncomputable def c1093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10337cf0ffc030c0cc0f3000c0c30f0c3f30
noncomputable def c1093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f003cc0f0c33cc8c0e3f3403230c8f0e
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1093t⟩
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  decide +kernel
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 526613397
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10337cf0ffc030c0cc0f3000c0c30f0c3f30
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3cf0c003c00f3033cc8c0e3f3403230c8f0e
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 526613437
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ff0ffc033cfcc0cf000c3c300cc3cf0
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f003cc0f0c33cc8c0e0f34fcd30c8f0e
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 526613457
noncomputable def c1096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003303bc0e30c8ccdf337c3233c7f3c03c433c00c3c303cf3cf1
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1096t⟩
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  decide +kernel
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 526613477
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003f3c8c0ef0cbccd30c8cf203c4f3cfcf3c3c00c3c300cf0ccd
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 526613497
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f340f1ffc033c3334cf0f3c033000c3c30fcc0ff0
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0cf0ec00cc0e0cc8f320c3b303
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 526613557
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333433c03c7cf000c3c30fcc3ff0
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf0e30c8f32303b003
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 526613597
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13334ff0ffc033cfcc0cf000c3c300cc3cf0
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3cf0f003cc0c0c33cc8c0e3f34c320cc8f0e
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 526621217
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf0e30c8f32303b003
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 1806637217
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30f3338c32303b003cfc70f10fc40f000c3c3003c4ccd
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 3086637217
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc0ec00cccd00c3c3003c4c32
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 8206637217
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f340f13337cf000c3c30fcc3ff0
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f0c3cf0f0033cc8c0e3c3b303
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 9486637217
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd00c40f13337cf000c3c30fcc3ff0
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f0c3cf0f0033cc8c0e3c3b303
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 15886637217
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff03bc32303b003f337cf133340f100c3c3033c4c32
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 21006637217
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccd0f343f1ffc00f10337cf003c0cf03cc003030c3c30fcc0ff0
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3ff03fc30f3c30cfc3033f3b0033c38c323cc8c0e333b303
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 526693237
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00ccfd30c8c0e03303cc00c3c3000300f1
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 526693337
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc03cc03c7f3000c3c300cc3cf0
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf0e30c8f32303b003
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 526693357
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33103c43cc0333cccff33ff0f033f3000c3c30f3c3f0c
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3cf0f0033038f0ecc0cf3233c8ffd3cf4cfd30c8ff2
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 526693437
noncomputable def c1111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003f0c8c0ef3f40f133f4c323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1111t⟩
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  decide +kernel
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 526693457
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc3230380f100c3c300ff0cfd
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 3086701217
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd03f7ff100f4cfdcfc70f10fc403100c3c3003c4ff1
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f0033f3bfcec03cc0e3338c323ff7ffdf0cbcce
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 4366701217
noncomputable def c1114tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c0c30f0c30f1
noncomputable def c1114tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ffdfff43fdc3f4cfdf3f73fd
noncomputable def c1114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1114tll c1114tlr
noncomputable def c1114trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce333bcce0f38c0e30cbc3200380ce
noncomputable def c1114trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f000f003003c0cf
noncomputable def c1114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1114trl c1114trr
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1114t⟩
theorem c1114tll_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tll.values = true := by
  decide +kernel
theorem c1114tlr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tlr.values = true := by
  decide +kernel
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1114tll c1114tlr (by decide +kernel) c1114tll_closed c1114tlr_closed
theorem c1114trl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114trl.values = true := by
  decide +kernel
theorem c1114trr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114trr.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1114trl c1114trr (by decide +kernel) c1114trl_closed c1114trr_closed
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 15886701217
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f7ff130f70fdcfc70f10fc4c3100c3c3003c4ff1
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc00cfceff3b03f333bc32303bffdcff4ffd30cbcce
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 17166701217
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdffc4cfdf3f43f1cfc40f100c3c30c3c4ff1
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffff3b003c0fcccef33bc32fff4c323038fce
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 8206709217
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80f133f4ffdfcc3cf000c3c300cc3ff0
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc30f3c3033f0033038f0e0f3b303
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 15886709217
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f4c3203c70f100c3c3030c4c3d
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff00300fc0ffcf38fce033b0ce0f3bfce
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 17166709217
noncomputable def c1119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30383cec00ccfd00c3c3003c4c32
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1119t⟩
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  decide +kernel
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 18446709217
noncomputable def c1120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fc3cec00fc0333f4c3200c3c3003c4c0e
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1120t⟩
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  decide +kernel
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 22286709217
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd30c8ff1ffc4cfd33c7cf100c3c3003c43f1
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fffcec00f03ff3383ce303bc0e3338fce
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 4366717217
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c80fd33f43fd33c0ff000c0c30f0c00f1
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3c3003c0cf0f380030038c0e033b003
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 8206717217
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdffc00f133f7f3000c3c300cc3cf0
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f0c3cf0f0033cc8c0e3c3b303
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 17166717217
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff333b003c0fccfd30c80f100c3c30c3c4c0e
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 21006717217
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c83f133f43fd0fc0ff000c3c3033c00f1
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0fff0033038cce3f383c3
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 527365237
noncomputable def c1126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300330c8c0e033003000300f1
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1126t⟩
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  decide +kernel
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 527373257
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300330c8c0e03c4030033000d
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 527381257
noncomputable def c1128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc3230380f100c00cc00c400d
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1128t⟩
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  decide +kernel
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 527413257
noncomputable def c1129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300330c8c0e03c4030033000d
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1129t⟩
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  decide +kernel
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 527421257
noncomputable def c1130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc3230380f100c00cc00c400d
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1130t⟩
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  decide +kernel
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 527453257
noncomputable def c1131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b003c3f403d03f4c3203c70ccc0c4c0c00c0c3003330f1
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1131t⟩
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  decide +kernel
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 527461257
noncomputable def c1132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec00cc3200f703df0c8c3103c70cc00c00cc33330f1
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1132t⟩
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  decide +kernel
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 527469257
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300330c8c0e03c4030033003d
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 527501257
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300330c8c0e03c4030033003d
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 1807365277
noncomputable def c1135tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ccf03c000ccc033300f0000c30030003c0c0f0
noncomputable def c1135tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f1c0fc4c3f1f0fc7c0f1003c700f1303c403f1
noncomputable def c1135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245964) c1135tll c1135tlr
noncomputable def c1135trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ecc0c8000ec003b00323cfc7f3f1000c83032
noncomputable def c1135trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003cc0033003ff0ce0c33b30ce3c3380003
noncomputable def c1135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c1135trl c1135trr
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1135t⟩
theorem c1135tll_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tll.values = true := by
  decide +kernel
theorem c1135tlr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tlr.values = true := by
  decide +kernel
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245964) c1135tll c1135tlr (by decide +kernel) c1135tll_closed c1135tlr_closed
theorem c1135trl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trl.values = true := by
  decide +kernel
theorem c1135trr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trr.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c1135trl c1135trr (by decide +kernel) c1135trl_closed c1135trr_closed
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 3087365277
noncomputable def c1136tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033000ccc0330c0f0000c000f0c03c3c0f0
noncomputable def c1136tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc4c3f1f0fc403f1c00c400f1c03c703f1
noncomputable def c1136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245964) c1136tll c1136tlr
noncomputable def c1136trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc003b30320003b00323cfc7f3f1000c83032
noncomputable def c1136trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003cc0033003ff0ce0c33b30ce3c3380003
noncomputable def c1136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1136trl c1136trr
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1136t⟩
theorem c1136tll_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tll.values = true := by
  decide +kernel
theorem c1136tlr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tlr.values = true := by
  decide +kernel
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245964) c1136tll c1136tlr (by decide +kernel) c1136tll_closed c1136tlr_closed
theorem c1136trl_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136trl.values = true := by
  decide +kernel
theorem c1136trr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136trr.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1136trl c1136trr (by decide +kernel) c1136trl_closed c1136trr_closed
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 4367365277
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f1000c803f10cfc4f3f1f03c000cc000c000f0303c000f1
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003c00033000cc00f0c338f0ce0c0c8000e0c03bf0ce
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 10767365277
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c03ccce0038c0e000c3f100c80cc00c00f003c4c32
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 12047365277
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300f00f000cc0e333b00330c83f100c80cc00c00f003c400e
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 17167365277
noncomputable def c1140tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033000ccc0330c0f0000c000f0c03c3c0f0
noncomputable def c1140tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc7c3f10cfc703f1003c700f100fc4c3f1
noncomputable def c1140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245964) c1140tll c1140tlr
noncomputable def c1140tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00fcc003300fff0cecc338f0ce0000c300e0003b000e0c0cbf3f1000cb0032cc0c830ce
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1140t⟩
theorem c1140tll_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tll.values = true := by
  decide +kernel
theorem c1140tlr_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tlr.values = true := by
  decide +kernel
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245964) c1140tll c1140tlr (by decide +kernel) c1140tll_closed c1140tlr_closed
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tr.values = true := by
  decide +kernel
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 23567365277
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f23fc80f200c8c3233c83cc03c43f000c00f003303f1
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff00ff03fc3fcfce000ccce30380ce0f3b003
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 24847365277
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe3038c320cc8f3203c43f100c00f00330032
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303fccfc0c3c30ccc3c00c3033c38cce000f303
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 1807365297
noncomputable def c1143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303b00303c40300330c32
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1143t⟩
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  decide +kernel
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 3087365297
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0ec00c0f100c00cc00c4c32
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 4367365297
noncomputable def c1145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc7ccc03c70f103330cc00c00f0c3c0ccc
noncomputable def c1145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fccec00c00ff0c8c0effc403230c8cce
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1145t⟩
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tl.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tr.values = true := by
  decide +kernel
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 8207365297
noncomputable def c1146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303b00303c40300330c32
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1146t⟩
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  decide +kernel
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 9487365297
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0ec00c0f100c00cc00c4c32
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 10767365297
noncomputable def c1148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f3038ccec00c3f100c80cc00c00f003c4c32
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1148t⟩
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  decide +kernel
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 12047365297
noncomputable def c1149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f000cc0e333b00330c83f100c80cc00c00f003c400e
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  decide +kernel
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 15887365297
noncomputable def c1150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fcc0e30cbc32c00cc3103c70cc00c00cc33330f1
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1150t⟩
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  decide +kernel
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 17167365297
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303b00303c40300330c32
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 22287365297
noncomputable def c1152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303b00303c40300330c32
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1152t⟩
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  decide +kernel
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 23567365297
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8c3203c8cf20f300f100c03f003303f1
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc00c03f3038cce3f3b03f
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 24847365297
noncomputable def c1154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc383323cc8c0e03c43f100c00f00330c32
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33f030f0c3333b003cc0ccc3
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1154t⟩
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 527365337
noncomputable def c1155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cc0e3c3b00303c4c3200c03300330f32
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1155t⟩
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  decide +kernel
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 527365357
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00ccf23fc8c0e0cc40f100c00cc0f30c32
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 1807365377
noncomputable def c1157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f130fc400f103330cccc303c70cf00033300f0000c30030033c0c0cc
noncomputable def c1157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00f30c3f3ccecc3383cce3000c300ecc0383332cc0c80332cccc830ce
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1157t⟩
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tl.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tr.values = true := by
  decide +kernel
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 4367365377
noncomputable def c1158tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b550019ec80000000ca04b550357ec8ad540d5fb20b550019ec82d54001fb22b550007ec8000000006000005dc71800000045dc5005522edec8
noncomputable def c1158tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad6a0cf6aa6b5aeafdaa9016a0cf6aa4b5a833daa9000b76f6aa405aeafdaa9016a03f6aa4b5a80fdaa9ad6a03f6aa4b5aeafdaa9
noncomputable def c1158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59650689) c1158tll c1158tlr
noncomputable def c1158trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b5a8007576016a8bb55daaa9000885eaaa400033a8b5a8007576000a0022ea8aa901176ba00008bb8e08002800050e000b771d43aaa9001abc2
noncomputable def c1158trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad54000259d5280000d232d54045e4deb55001a95f0154000100eb55000091fad6a0d5d5d8b5a8019576ad6a00655d805522ee91f
noncomputable def c1158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780211156342) c1158trl c1158trr
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931583615874) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xd001906ae045d17722ed0011771c0038000), (unpackWindows 9 3 5 0x56b52d6a02d6aa956aa2d5402a80028000), c1158t⟩
theorem c1158tll_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tll.values = true := by
  decide +kernel
theorem c1158tlr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tlr.values = true := by
  decide +kernel
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59650689) c1158tll c1158tlr (by decide +kernel) c1158tll_closed c1158tlr_closed
theorem c1158trl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158trl.values = true := by
  decide +kernel
theorem c1158trr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158trr.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780211156342) c1158trl c1158trr (by decide +kernel) c1158trl_closed c1158trr_closed
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931583615874) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 9487365377
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc83f130cbc323330c3100c00f003300f1
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c0c3c30f00f333b003303830e3c3b303
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 10767365377
noncomputable def c1160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f0c3c03f0033c38ccecc0cf3230c833203c403003c00cc0fc4c0e
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1160t⟩
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  decide +kernel
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 12047365377
noncomputable def c1161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x38c320cc8f3203c43f100c00f00330032
noncomputable def c1161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3f303c30f00fc00cc033c38cce000c303
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1161t⟩
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tl.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tr.values = true := by
  decide +kernel
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 17167365377
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c80332003c403f10c0c80ccc30f3000cc000c00cf030330cfcc
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cfccf3f0f338c003300ff3ff20c03b3cf20fccb30f2ccfc830ce
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 22287365377
noncomputable def c1163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3323cc8c32f3c43f1f0cbccc03c40cc00c00f03330cf1
noncomputable def c1163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ff33fcc0c0c3c30ff0e333830e303bc0e3c3b003
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1163t⟩
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  decide +kernel
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 23567365377
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc8c320cc8f320f300f100c00f003303f1
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3c3c0ff33fc00f3033c38cce3f3b0c3
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 24847365377
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e30c83323cc80f100c00f003303f1
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fc30ccc3c0ff3033c38ccec00c0c3
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 1807365397
noncomputable def c1166tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xae41d43800055c8382000a00014380006aa32810000000ca0400020e328101555767b24aa932aece82aa4cabb280aa922aece800000455c5000000001800000e41c6000003b551802aa48abb2800555595774
noncomputable def c1166tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x20cabb56c05555da95700208abb56d5d5011563b0155572247c002b2aeb2b575556558ec05500004032aba8ab9598aaeb2ae5662abacab2aa800055d6816000a0022aa8aaea2acaaa0001576ab0800022ae403
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733304078) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xabb4ed56aca8115655c8ab995622acab900021c838000), (unpackWindows 4 3 5 0x2aba02a80028000), c1166t⟩
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tl.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tr.values = true := by
  decide +kernel
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733304078) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 3087365397
noncomputable def c1167tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa85a6eaa100013720e0800000032810000838ca04aa8226eaa10000eb4dc50aa8226d7540000000060000039071800000044dc50aa85a6d754
noncomputable def c1167tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15536bad0c000226e403000169b900c0554dc881f542a044dae950abad36ba000ae41d43800280089aa000ad75a6a80550000403
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6baceb4c089da6e44dd36bad36a26d9b900021c838000), (unpackWindows 4 3 5 0x2aa002a80028000), c1167t⟩
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tl.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tr.values = true := by
  decide +kernel
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 4367365397
noncomputable def c1168tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x555dd9ec80000000ca04b550019ec82d540d5fb22b550357ec8ad540067b22b550007ec82d548bb7b2000001177140000000060000039071802d54001fb22b5522edec8
noncomputable def c1168tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b5a833daa9000aecf6aa405a833daa92d6babf6aa6b5aeafdaa92d6a0cf6aa4b5addbdaa9ad6b76f6aa6b5a80fdaa9016a03f6aa4b5a80fdaa9016b76f6aa405aeafdaa9
noncomputable def c1168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34484865) c1168tll c1168tlr
noncomputable def c1168trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb5aa2ed576ad6a8bb55d8b5a8007576aaa4002217aaa90000ceaad6a001d5d80028008baaaaa4045dae8002b90750e00017720e08002800050e2aa48bbb28aaa9001abc2
noncomputable def c1168trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b5500009672d548bba59eb5501179370155772247d5280000d23ad54006a57c055000040300008bb900eb5a8019576ad6a0d5d5d8b5a8019576016b77655dab55000091f
noncomputable def c1168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780211156342) c1168trl c1168trr
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931583615874) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x35776400c8357022e8bb9176ddc80010e41c0038000), (unpackWindows 9 3 5 0x56b52d6a02d6aa956aa2d5402a80028000), c1168t⟩
theorem c1168tll_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tll.values = true := by
  decide +kernel
theorem c1168tlr_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tlr.values = true := by
  decide +kernel
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34484865) c1168tll c1168tlr (by decide +kernel) c1168tll_closed c1168tlr_closed
theorem c1168trl_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168trl.values = true := by
  decide +kernel
theorem c1168trr_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168trr.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780211156342) c1168trl c1168trr (by decide +kernel) c1168trl_closed c1168trr_closed
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931583615874) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 9487365397
noncomputable def c1169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c80f10fc4032333003100c00f00330c31
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3f303c30f00f333b003fcc8c0e3c38303
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1169t⟩
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tl.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 10767365397
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc803230c80f100c00f003303f1
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f0c3c03c3033c38ccec00f303
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 12047365397
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038c323cc800e03c43f100c00f00330032
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330fcc0f0c3c03cc033338003c00c303
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
