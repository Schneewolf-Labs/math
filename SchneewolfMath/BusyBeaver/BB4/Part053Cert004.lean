import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def c299M : Machine 4 := unpackMachine4 5824773547
noncomputable def c299tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1500167520a890059d30ba2401674c3a890059d3044960000400000668f10000000000400a838000100931600004000028059a20
noncomputable def c299tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x112580028e4bdd028e7523b740a39d48475028e75200540a39d48bdd00167523b740059d4847500167520b740a39d48
noncomputable def c299tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787053124936) c299tlll c299tllr
noncomputable def c299tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a3a2ceae86f7b8b3aba1edee2ceae851db8b3aba1000a2ceae8405b8b3aba100014788a040000b347950150000b274b7b8b3aba1
noncomputable def c299tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e8ec73aba1edef1ceae851dbc73aba12a3b1ceae84b7bc73aba1ea3a2ceae84002c73aba1016f1ceae86f7bc73aba1
noncomputable def c299tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3199359757217) c299tlrl c299tlrr
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c299tll c299tlr
noncomputable def c299trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbdd02cebb27a890051cad01502cebb24b740b3aec9ea24000b2b4a890051cad4498000b2b4a890002cadba24000b2b6e890051cad
noncomputable def c299trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8e805946abdee01651abb7b805946a476e01651a805b805946a47502cebb24002800040a000b9a3d028b7b805946a
noncomputable def c299trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4085599416009) c299trll c299trlr
noncomputable def c299trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xea24000162c05400003834498000162ee89000058bbdee28e51abb7b8a3946aea3a01651a805b8a3946a2dee28e51a91db8a3946a
noncomputable def c299trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b7400519674750000a59cb740051967bdd0014659ef740002967ba24000991ca8900595d32dd0000a59fb740002967
noncomputable def c299trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22560327999) c299trrl c299trrr
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3199348348010) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4024056392609) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x28e402c8b3400a39a3c0010000), (unpackWindows 19 3 5 0x1d476e8e951d476fdbdef7b96f7016fd44ae89151244988ea3b745ee82dd002a00028000), c299t⟩
theorem c299tlll_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlll.values = true := by
  decide +kernel
theorem c299tllr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tllr.values = true := by
  decide +kernel
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787053124936) c299tlll c299tllr (by decide +kernel) c299tlll_closed c299tllr_closed
theorem c299tlrl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlrl.values = true := by
  decide +kernel
theorem c299tlrr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlrr.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3199359757217) c299tlrl c299tlrr (by decide +kernel) c299tlrl_closed c299tlrr_closed
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trll_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trll.values = true := by
  decide +kernel
theorem c299trlr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trlr.values = true := by
  decide +kernel
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4085599416009) c299trll c299trlr (by decide +kernel) c299trll_closed c299trlr_closed
theorem c299trrl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trrl.values = true := by
  decide +kernel
theorem c299trrr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trrr.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22560327999) c299trrl c299trrr (by decide +kernel) c299trrl_closed c299trrr_closed
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3199348348010) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4024056392609) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 8384773207
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc403310f30330c0033033cc0003033c00ccc0330000000030000f00030c0
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3303cc30f30cccc033330ccc00f0c30830020f008033d300f4cc3d30cf43cc2
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 9664773447
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x203d500000b090000027da4c540000000085017603df6934551d80f0000957c00001a4c21404f54b0027da1800014009f68c05309000002000000000000800b1890000020000001f6930801d80f7da5d144
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x14c09f6984f15d80009f3dad52c60000090300015f6933028015d09f6a062005300000240e03d109f6975d3d52c0000180800057da61d310053000027c9603d509f6932d80f4427da5d34000500000c0a
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 372485333753637) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x9f09f69f693000080000), (unpackWindows 9 3 6 0x57600057603d57603c014c3d52d52c6000140000), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 372485333753637) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 10944773207
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f73cc0000c40331cc3000cc00000330000c3003cc0
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f300ccc3333003c30c230cf430020f0083cc2
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 12224773247
noncomputable def c303tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c0ccc00f300003033c000000330003c000fc00
noncomputable def c303tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f40331000f400cc033003cc0cf3000031
noncomputable def c303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209088) c303tll c303tlr
noncomputable def c303trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30830020f008033d030f4cc3d0f0f4c33d
noncomputable def c303trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c3cc00f3303c3c33300cc3033330ccc333
noncomputable def c303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c303trl c303trr
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c303t⟩
theorem c303tll_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tll.values = true := by
  decide +kernel
theorem c303tlr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tlr.values = true := by
  decide +kernel
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209088) c303tll c303tlr (by decide +kernel) c303tll_closed c303tlr_closed
theorem c303trl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303trl.values = true := by
  decide +kernel
theorem c303trr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303trr.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c303trl c303trr (by decide +kernel) c303trl_closed c303trr_closed
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 12224773447
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300f4003100cc73cc0033003cc0003f030c0ccc00f300cf0000000cc000f0003f00330c0
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c3cc00f3303c3c330c0cccc3330ccc3cc20f00830c230cf4cc3d0f0f4033d0c008c033
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 2) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 12224773567
noncomputable def c305tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c0ccc00f3000c3033c000000330003c000fc00
noncomputable def c305tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330f4c03d0c0f400310f3033cc0003f00331
noncomputable def c305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3264) c305tll c305tlr
noncomputable def c305trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30330f30803c2300cc3c0200cf4c33d0c00830c2
noncomputable def c305trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333cc30f0033cc00f0f0cc033330ccccc0f
noncomputable def c305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c305trl c305trr
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c305t⟩
theorem c305tll_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tll.values = true := by
  decide +kernel
theorem c305tlr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tlr.values = true := by
  decide +kernel
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3264) c305tll c305tlr (by decide +kernel) c305tll_closed c305tlr_closed
theorem c305trl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trl.values = true := by
  decide +kernel
theorem c305trr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trr.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c305trl c305trr (by decide +kernel) c305trl_closed c305trr_closed
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 2) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 14784773207
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3310f3033cc0000c730c00000330000c3000cc0
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfcc033300fc30c200cf4c33d0c0083cc2
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 2) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 16090373207
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5b0a18eed2aa60175344aa9c31d4d100018ed1a5400051a228100002ed1a540550002e9d000b0c76960b6d8050c382db70c430e0000768d10000000000400aa38000100000a01768a00000002281
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5b620edfb01558ed26dc05b0a0edfb01540000e0d5348a1887654d388621d80550bb49b70155883bd38002c1deb2a0154283bd38aa98050726000a0001428002f68d50a2aa70c41c995348002876
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24530489069) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x431d00bb886050c63b417690c40028620e141dda340010000), (unpackWindows 5 3 5 0xb62aa602a80028000), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 2) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24530489069) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 17344773207
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f73cc0000c40331cc3000cc00000330000c3003cc0
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cff3cc2300ccc03f0c30b30c230cf43002cc0083cc2
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 18624773447
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1a988a072fa8000589665fdd4e3519978002af400000008a05f55805dd18000a01774c0ac480001000000000040166480001000001dd4c401997f7578c4
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1582eeb33cacc805d7eb000bdd4d82aab300004830158000120f2f88bbabdd7d560000c0b2fa8bba9adaacc000ba940560002ea5cbe22eeaf34002800060a
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12298645) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5d1775dd4c0010000), (unpackWindows 8 3 5 0x2b3397d599780ac7d5755980028000), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 2) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12298645) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 21184773207
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f300ccc03f0c308033d0c0083cc200cc43cc0000c430c000003300003300c03d
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 22474373207
noncomputable def c311tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22812c6c0155c8271b0055720b46c0155c8000055cb10000000000400a838000100b20e00004000028055720
noncomputable def c311tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d1b004d8a1b4660136284b1b004d8a19c6c0136284b19804d8a100002ab96540540002a9d8d90000aa76719804d8a1
noncomputable def c311tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60170881) c311tll c311tlr
noncomputable def c311trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23688002b36b46c0001028002d5cb40a8ce2000acd8002800040a01622aba7663388aae9d98da22aba76671b000040a
noncomputable def c311trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x236400026d78d900000e0c0540aae6af8cd00009b5cb1b005543a2c6601550ea719805543ab46601550e80540000383
noncomputable def c311tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23767739190) c311trl c311trr
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761059489) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x55155d572c0010000), (unpackWindows 13 3 5 0x5a369c6c58dad19ce332c671b4633880b18d9002a00028000), c311t⟩
theorem c311tll_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tll.values = true := by
  decide +kernel
theorem c311tlr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tlr.values = true := by
  decide +kernel
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60170881) c311tll c311tlr (by decide +kernel) c311tll_closed c311tlr_closed
theorem c311trl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311trl.values = true := by
  decide +kernel
theorem c311trr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311trr.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23767739190) c311trl c311trr (by decide +kernel) c311trl_closed c311trr_closed
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 2) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761059489) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 22490373207
noncomputable def c312tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30333000030030c00f0033c00000003000cc0003300
noncomputable def c312tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330f4003d300f40c3d00cc430f10f3033cc0000c43cf1
noncomputable def c312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3264) c312tll c312tlr
noncomputable def c312trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf038000e0c038f00e0f00830c230cf400020c0083cc2
noncomputable def c312trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f30cccc03f330fc0c333cc380033300cccc33
noncomputable def c312tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c312trl c312trr
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c312t⟩
theorem c312tll_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tll.values = true := by
  decide +kernel
theorem c312tlr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tlr.values = true := by
  decide +kernel
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3264) c312tll c312tlr (by decide +kernel) c312tll_closed c312tlr_closed
theorem c312trl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312trl.values = true := by
  decide +kernel
theorem c312trr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312trr.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c312trl c312trr (by decide +kernel) c312trl_closed c312trr_closed
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 22493573207
noncomputable def c313tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000cc00f3033cc0ccc0030c0000033000cf00330c0
noncomputable def c313tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f4cc3d00cf4c33d0f3c433f100cc40f310c3c4c03d
noncomputable def c313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c313tll c313tlr
noncomputable def c313trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f338fc0e3cc38f0ce0f30833c20c0083c020c308f00e
noncomputable def c313trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333fcc33f0ccfcc0ff0c0fccc3f330ccc333300fc3c3f
noncomputable def c313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c313trl c313trr
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c313t⟩
theorem c313tll_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tll.values = true := by
  decide +kernel
theorem c313tlr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tlr.values = true := by
  decide +kernel
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c313tll c313tlr (by decide +kernel) c313tll_closed c313tlr_closed
theorem c313trl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313trl.values = true := by
  decide +kernel
theorem c313trr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313trr.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c313trl c313trr (by decide +kernel) c313trl_closed c313trr_closed
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 22522373207
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3083cc200cf40ff1300f430020c3c4003100cc430c0000033000033003cf1
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff03ffcc03f0fff8c03330cfc03fe0cff830fe3c0f8f33e0f3f80ffe
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 2) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 22525573207
noncomputable def c315tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f1000c4033103cc40cc00000330000c3000fc0
noncomputable def c315tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc203ff430020c308033d0cfc43ff1300f403fd
noncomputable def c315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c315tll c315tlr
noncomputable def c315trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f3cff8fffe300ccf0fe0ff08f03e3ccf8fcfe
noncomputable def c315trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc33ff33ffc3cff303fc30ff333fcc3ff
noncomputable def c315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49983) c315trl c315trr
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c315t⟩
theorem c315tll_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tll.values = true := by
  decide +kernel
theorem c315tlr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tlr.values = true := by
  decide +kernel
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c315tll c315tlr (by decide +kernel) c315tll_closed c315tlr_closed
theorem c315trl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trl.values = true := by
  decide +kernel
theorem c315trr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trr.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49983) c315trl c315trr (by decide +kernel) c315trl_closed c315trr_closed
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 23744773207
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300fcc33f0f30830020c308c033300f4003100cc430c000003300003300033d
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 25024773267
noncomputable def c317tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26b98002b3c2cec015608173b0055820b4ec0156080000560d10000000000400a838000100b20e00004000028055820
noncomputable def c317tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27698ab05d99d90000aa740598ab05d99ae62ac17640000ab069501662ac2cf0000000228100010688a040540002a9d
noncomputable def c317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2708379544380) c317tll c317tlr
noncomputable def c317trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27640000383b4d60155108b3b005544201500000e0cb3580554425cec000102ad3b000040a000b58350297358055442
noncomputable def c317trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x276400027d7000b583e68c0540ab07b79ad00009f5d73b004f9a35cd6013e68ed35804f9a32cec013e68ed3b004f9a3
noncomputable def c317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770275867043) c317trl c317trr
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089674) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x55156158340010000), (unpackWindows 13 3 5 0x5a765cec59da769cd73016769ad735966b9d9002a00028000), c317t⟩
theorem c317tll_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tll.values = true := by
  decide +kernel
theorem c317tlr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tlr.values = true := by
  decide +kernel
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2708379544380) c317tll c317tlr (by decide +kernel) c317tll_closed c317tlr_closed
theorem c317trl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317trl.values = true := by
  decide +kernel
theorem c317trr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317trr.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770275867043) c317trl c317trr (by decide +kernel) c317trl_closed c317trr_closed
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089674) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 707981207
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c403100030003003031
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038c02f3c403dc0f7c02
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 711181207
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b033300803dc0f4c0e33c40f1c3c40310000c00c0c7cf1
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 714381207
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc0e00ccc02c0f7002303bcf1c3c4cf1c0c4000300003103c403d
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 717581207
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b033300803dc0f4c0e33c40f1c3c40310000c00c0c7cf1
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 723981227
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c7c0c00c7031003300c00030003000c0c
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc02303bc0e00f703dc3c4cf1f3c4c02
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 723981247
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0ef03b03d33c403d30080f100c7031c030000300000c30330f1
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 723981267
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c700c0000c000030c0c
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033303bc0e00cf00200f703d0008c02
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 723981287
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c700c0000c000030c0c
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc0e00ccc0233c403dc0f4c0e
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 723981327
noncomputable def c326tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc30f0cf03300c303030c3f00f003300c000003000f00000c
noncomputable def c326tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc4cf1f3c73f103c4c31f0c40313330fccc0c70f1
noncomputable def c326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c326tll c326tlr
noncomputable def c326trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff4c02cff7cfd0ff4ffdc3f733d03f7c3dc0f4c3d0cf4cfd
noncomputable def c326trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccfceff3b3333338f0efc38c0e3c0bf02f03bcce
noncomputable def c326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c326trl c326trr
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c326t⟩
theorem c326tll_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tll.values = true := by
  decide +kernel
theorem c326tlr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tlr.values = true := by
  decide +kernel
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c326tll c326tlr (by decide +kernel) c326tll_closed c326tlr_closed
theorem c326trl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326trl.values = true := by
  decide +kernel
theorem c326trr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326trr.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c326trl c326trr (by decide +kernel) c326trl_closed c326trr_closed
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 723981347
noncomputable def c327tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc30ccccc33c0c0c30f0cc030fc00030f000000c003300c0c
noncomputable def c327tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100f73f1f3c43f13fc40f1c3c4c3100c7031f0c4cf1
noncomputable def c327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c327tll c327tlr
noncomputable def c327trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300bc023ff43fdcff7ffd33f40fdc3f433d30f7c3dccf7cfd
noncomputable def c327trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf0333f3bfcecccff0e333bc0efc08c0e3c3bcce
noncomputable def c327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c327trl c327trr
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c327t⟩
theorem c327tll_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tll.values = true := by
  decide +kernel
theorem c327tlr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tlr.values = true := by
  decide +kernel
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c327tll c327tlr (by decide +kernel) c327tll_closed c327tlr_closed
theorem c327trl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327trl.values = true := by
  decide +kernel
theorem c327trr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327trr.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c327trl c327trr (by decide +kernel) c327trl_closed c327trr_closed
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 723981367
noncomputable def c328tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3330f0cfc3030c3033c0ccc3000c3300fc0f000000c000c003c0300c
noncomputable def c328tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f703d30f7ff1cfc4ff100f7cf1c3c4cf1f0c4031c0c4c3103c43f1
noncomputable def c328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c328tll c328tlr
noncomputable def c328trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x38f02fc08c02000b002f008ffd0ff73fd33f733d03f70fdf3f7ffd
noncomputable def c328trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cf033ff380330ccfccefc38ccecc38c0ef03830e3c38fce
noncomputable def c328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c328trl c328trr
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c328t⟩
theorem c328tll_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tll.values = true := by
  decide +kernel
theorem c328tlr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tlr.values = true := by
  decide +kernel
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c328tll c328tlr (by decide +kernel) c328tll_closed c328tlr_closed
theorem c328trl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328trl.values = true := by
  decide +kernel
theorem c328trr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328trr.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c328trl c328trr (by decide +kernel) c328trl_closed c328trr_closed
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 723981447
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4031c0c4c31c0f0c3c0000c0000f3c3c
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc02303bc0e00f703dc3c4cf1f3c4c02
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 723981467
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0f0031c0c703c0000c0000f0c3c
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f008c0ef03b03d33c7cf100f4c02
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 730381207
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc3c4cf100f70310000c0000c40f1
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc0e00cf00ec008c020038c0e
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 2013581207
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7c3103c70f100c703100030003000c31
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0f303bc0ec0f4c02f00b033
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 3293581207
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c00fc03fc0e3008c0ec0cc03dc3c4cf1c0c4000300003103c703d
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 4573581207
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc3c4cf100f70310000c0000c40f1
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc0cc00fc03fc0ec008c023038033
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 5853581207
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf70f133c70310000c0000c40f1
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03c0333008c0ef03b033
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 9693581207
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c03cf00e0c008300e300cc30f1000f40031000033000003c4c03d
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 10973581207
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f430f1000f40031000003000cc00000f1
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cc0330003cf00e0c008000e0c0380033
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 16093581207
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1c0c4c310000c0000c7c31
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3f303bc0ec0f4c02f00b033
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 17373581207
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc3c4cf1f3c70310000c0000c40f1
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00ff03f30ffc0e300bc02303b033
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 739981227
noncomputable def c340tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccc0f33c0c03330ccf00000c0003000300300c
noncomputable def c340tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf130c7c31ff30031c0c40f1
noncomputable def c340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c340tll c340tlr
noncomputable def c340trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c340trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcfe3ffbffe30fbc3efff4c02f008cfe
noncomputable def c340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c340trl c340trr
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c340t⟩
theorem c340tll_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tll.values = true := by
  decide +kernel
theorem c340tlr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tlr.values = true := by
  decide +kernel
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c340tll c340tlr (by decide +kernel) c340tll_closed c340tlr_closed
theorem c340trl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340trl.values = true := by
  decide +kernel
theorem c340trr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340trr.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c340trl c340trr (by decide +kernel) c340trl_closed c340trr_closed
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 739981247
noncomputable def c341tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ff30031c0c7c0c0000c00f003ccc
noncomputable def c341tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f7ff100f73f133c7cf10fc4ff1
noncomputable def c341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c341tll c341tlr
noncomputable def c341trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdf0f40fdc3f7cfd
noncomputable def c341trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff8cfe3008c3ef0fbcfe
noncomputable def c341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c341trl c341trr
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c341t⟩
theorem c341tll_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tll.values = true := by
  decide +kernel
theorem c341tlr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tlr.values = true := by
  decide +kernel
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c341tll c341tlr (by decide +kernel) c341tll_closed c341tlr_closed
theorem c341trl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341trl.values = true := by
  decide +kernel
theorem c341trr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341trr.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c341trl c341trr (by decide +kernel) c341trl_closed c341trr_closed
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 739981267
noncomputable def c342tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c342tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ff100f703d0fc73f1c3c4cf1f3c4ff1
noncomputable def c342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c342tll c342tlr
noncomputable def c342trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008ffdfff7002f3f43fd03f70fd33f73fd
noncomputable def c342trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccffefff803333fbcfe30fbc3ec3fb3fe
noncomputable def c342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c342trl c342trr
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c342t⟩
theorem c342tll_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tll.values = true := by
  decide +kernel
theorem c342tlr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tlr.values = true := by
  decide +kernel
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c342tll c342tlr (by decide +kernel) c342tll_closed c342tlr_closed
theorem c342trl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342trl.values = true := by
  decide +kernel
theorem c342trr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342trr.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c342trl c342trr (by decide +kernel) c342trl_closed c342trr_closed
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 739981327
noncomputable def c343tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc33c0c0c3300cff0000c3033cc0fc00cc0f000000c000c003c00fc0
noncomputable def c343tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc4cf103c70f1f3c4c3100c70313f33f0c3333cccff33c31
noncomputable def c343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c343tll c343tlr
noncomputable def c343trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff73fd3ff7cfdc3f4cfd0ff7f3dccf4f3df0f403dc0f4c3d0cf40fd
noncomputable def c343trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f3fffbcfe3ffb033fcfbc3e3cfbf02f008f0230f8cfe
noncomputable def c343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c343trl c343trr
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343tll_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tll.values = true := by
  decide +kernel
theorem c343tlr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tlr.values = true := by
  decide +kernel
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c343tll c343tlr (by decide +kernel) c343tll_closed c343tlr_closed
theorem c343trl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343trl.values = true := by
  decide +kernel
theorem c343trr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343trr.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c343trl c343trr (by decide +kernel) c343trl_closed c343trr_closed
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 739981447
noncomputable def c344tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31fff0031c0c7c3c0000c00f003cfc
noncomputable def c344tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3fc7ff100f43f1c3c4cf1f3c73f1
noncomputable def c344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c344tll c344tlr
noncomputable def c344trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfdf0f40fdc3f7cfd
noncomputable def c344trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff8cfef008c3ef0fbcfe
noncomputable def c344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c344trl c344trr
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c344t⟩
theorem c344tll_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tll.values = true := by
  decide +kernel
theorem c344tlr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tlr.values = true := by
  decide +kernel
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c344tll c344tlr (by decide +kernel) c344tll_closed c344tlr_closed
theorem c344trl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344trl.values = true := by
  decide +kernel
theorem c344trr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344trr.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c344trl c344trr (by decide +kernel) c344trl_closed c344trr_closed
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 739981467
noncomputable def c345tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fff0031c0c7c3c0000c00f003cfc
noncomputable def c345tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f7ff100f73f133c7cf10fc4ff1
noncomputable def c345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c345tll c345tlr
noncomputable def c345trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfdf0f40fdc3f7cfd
noncomputable def c345trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff8cfef008c3ef0fbcfe
noncomputable def c345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c345trl c345trr
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c345t⟩
theorem c345tll_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tll.values = true := by
  decide +kernel
theorem c345tlr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tlr.values = true := by
  decide +kernel
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c345tll c345tlr (by decide +kernel) c345tll_closed c345tlr_closed
theorem c345trl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345trl.values = true := by
  decide +kernel
theorem c345trr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345trr.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c345trl c345trr (by decide +kernel) c345trl_closed c345trr_closed
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 743181207
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc3ef0f8c0200f703df008cf103c70f1c0c40003000031f0c7cf1
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 746381207
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303330fbc3e300803dc0f7c0233c40f1c3c40310000c00c0c7cf1
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 3309581207
noncomputable def c348tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c40310000c00f003031
noncomputable def c348tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f403dcfc4ff1ffc703d
noncomputable def c348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c348tll c348tlr
noncomputable def c348trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3efff4c0230fb3fd33f7cfd0ff4ffd
noncomputable def c348trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33f033f3f8ffefffbc33
noncomputable def c348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c348trl c348trr
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348tll_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tll.values = true := by
  decide +kernel
theorem c348tlr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tlr.values = true := by
  decide +kernel
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c348tll c348tlr (by decide +kernel) c348tll_closed c348tlr_closed
theorem c348trl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348trl.values = true := by
  decide +kernel
theorem c348trr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348trr.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c348trl c348trr (by decide +kernel) c348trl_closed c348trr_closed
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 4589581207
noncomputable def c349tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c349tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c349tll c349tlr
noncomputable def c349trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe3ffb0fe33fbcfec0f8c3efff7002300bc3e
noncomputable def c349trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff0ccc0f00cf03330cfc0f
noncomputable def c349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c349trl c349trr
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349tll_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tll.values = true := by
  decide +kernel
theorem c349tlr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tlr.values = true := by
  decide +kernel
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c349tll c349tlr (by decide +kernel) c349tll_closed c349tlr_closed
theorem c349trl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349trl.values = true := by
  decide +kernel
theorem c349trr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349trr.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c349trl c349trr (by decide +kernel) c349trl_closed c349trr_closed
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 5869581207
noncomputable def c350tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c350tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c350tll c350tlr
noncomputable def c350trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfe3ffbffe30fbc3e3ff7ffd3008cfe
noncomputable def c350trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3f3cff03c0cff0cc00fc03f0cf
noncomputable def c350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c350trl c350trr
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c350t⟩
theorem c350tll_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tll.values = true := by
  decide +kernel
theorem c350tlr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tlr.values = true := by
  decide +kernel
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c350tll c350tlr (by decide +kernel) c350tll_closed c350tlr_closed
theorem c350trl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350trl.values = true := by
  decide +kernel
theorem c350trr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350trr.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c350trl c350trr (by decide +kernel) c350trl_closed c350trr_closed
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 9709581207
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb0842af4002d610abd000a015e68400056156950150000ae74b378002bad00017ab5a5400055ad28100010ab4a066f5800010000000000400a83800010000000008a040004215695
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x57d610857015f7ac215c0578af583701500000e0cb37800058b015f084215c002c2157b6000b5855ed8002800040a0166015eaf40028af56cd000b7ab5ed805980027de
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770378429) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b8af5ac2b0856f58561084217ab40010000), (unpackWindows 5 3 5 0xb32cde02a00028000), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770378429) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 12269581207
noncomputable def c352tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x176b4a04b158b72e602c57cdcb9800000002281000f79638e0003ee58e3800000000400a838000100ac560000400b15eef2e60
noncomputable def c352tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16a016ef14b588002dad016379736b4058ee5cdad0150000b6740004b1cd9d00018e6ca040006eed6950001cddda54002805baa1
noncomputable def c352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116314753) c352tll c352tlr
noncomputable def c352trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d62000162c002cb1c8ee01500000e0c0004b0e383000a2dde2d8002f3778b6000a2dddb54002800040a000bbbb62d805a80028ee
noncomputable def c352trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x163b9617cc058805b95f01632e6e57c058de585f3000bbbcb11c0028b72c470001b961c5c0588b779370163cdde4dc002f372c47
noncomputable def c352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98928407) c352trl c352trr
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 750369733) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x12c7372e5e5c9736016f72c5e58e6ee2ddf9b90b72dde5bbb40010000), (unpackWindows 6 3 5 0x5a96b1016202a00028000), c352t⟩
theorem c352tll_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tll.values = true := by
  decide +kernel
theorem c352tlr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tlr.values = true := by
  decide +kernel
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116314753) c352tll c352tlr (by decide +kernel) c352tll_closed c352tlr_closed
theorem c352trl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trl.values = true := by
  decide +kernel
theorem c352trr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trr.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98928407) c352trl c352trr (by decide +kernel) c352trl_closed c352trr_closed
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 750369733) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 16109581207
noncomputable def c353tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c40f1c3c40310000c00f003031
noncomputable def c353tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0f4c3df0f7ff10fc73f13fc403d
noncomputable def c353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c353tll c353tlr
noncomputable def c353trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efff4c02f00b3fd33f7cfd0ff4ffd
noncomputable def c353trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffffe33fbcfe3ffb033
noncomputable def c353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c353trl c353trr
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c353t⟩
theorem c353tll_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tll.values = true := by
  decide +kernel
theorem c353tlr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tlr.values = true := by
  decide +kernel
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c353tll c353tlr (by decide +kernel) c353tll_closed c353tlr_closed
theorem c353trl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353trl.values = true := by
  decide +kernel
theorem c353trr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353trr.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c353trl c353trr (by decide +kernel) c353trl_closed c353trr_closed
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 17389581207
noncomputable def c354tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c40310000c00f003031
noncomputable def c354tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd30f7c3d03f403dcfc4ff1ffc703d
noncomputable def c354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c354tll c354tlr
noncomputable def c354trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e300bc0230f8ffdf3f43fdcff7ffd
noncomputable def c354trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ff033f3f8ffefffbc33
noncomputable def c354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c354trl c354trr
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c354t⟩
theorem c354tll_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tll.values = true := by
  decide +kernel
theorem c354tlr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tlr.values = true := by
  decide +kernel
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c354tll c354tlr (by decide +kernel) c354tll_closed c354tlr_closed
theorem c354trl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354trl.values = true := by
  decide +kernel
theorem c354trr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354trr.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c354trl c354trr (by decide +kernel) c354trl_closed c354trr_closed
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 18669581207
noncomputable def c355tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c40310000c00f003031
noncomputable def c355tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f403dcfc4ff1ffc703d
noncomputable def c355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c355tll c355tlr
noncomputable def c355trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3efff4c0230fb3fd33f7cfd0ff4ffd
noncomputable def c355trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ff033f3f8ffefffbc33
noncomputable def c355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c355trl c355trr
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c355t⟩
theorem c355tll_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tll.values = true := by
  decide +kernel
theorem c355tlr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tlr.values = true := by
  decide +kernel
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c355tll c355tlr (by decide +kernel) c355tll_closed c355tlr_closed
theorem c355trl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trl.values = true := by
  decide +kernel
theorem c355trr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trr.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c355trl c355trr (by decide +kernel) c355trl_closed c355trr_closed
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 22509581207
noncomputable def c356tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c40310000c00f003031
noncomputable def c356tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f403dcfc4ff1ffc703d
noncomputable def c356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c356tll c356tlr
noncomputable def c356trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3efff4c0230fb3fd33f7cfd0ff4ffd
noncomputable def c356trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ff033f3f8ffefffbc33
noncomputable def c356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c356trl c356trr
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c356t⟩
theorem c356tll_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tll.values = true := by
  decide +kernel
theorem c356tlr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlr.values = true := by
  decide +kernel
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c356tll c356tlr (by decide +kernel) c356tll_closed c356tlr_closed
theorem c356trl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trl.values = true := by
  decide +kernel
theorem c356trr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trr.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c356trl c356trr (by decide +kernel) c356trl_closed c356trr_closed
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 23789581207
noncomputable def c357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c40310000c00f003031
noncomputable def c357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f403dcfc4ff1ffc703d
noncomputable def c357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c357tll c357tlr
noncomputable def c357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3efff4c0230fb3fd33f7cfd0ff4ffd
noncomputable def c357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ff033f3f8ffefffbc33
noncomputable def c357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c357trl c357trr
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c357t⟩
theorem c357tll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tll.values = true := by
  decide +kernel
theorem c357tlr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlr.values = true := by
  decide +kernel
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c357tll c357tlr (by decide +kernel) c357tll_closed c357tlr_closed
theorem c357trl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trl.values = true := by
  decide +kernel
theorem c357trr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trr.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c357trl c357trr (by decide +kernel) c357trl_closed c357trr_closed
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 755981227
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031c330ccc00c700c0000c0000300cc
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc3ef0fb03dc3c4cf100f4c02
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 755981327
noncomputable def c359tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc033003c03c0000030003000300
noncomputable def c359tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3030ccc30c0c3f0000cc033c0c
noncomputable def c359tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3264) c359tlll c359tllr
noncomputable def c359tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c70f133c7c31c0c4c3103c7fcccf30fccf3300ccc330ccc0f30031
noncomputable def c359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c359tll c359tlr
noncomputable def c359trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff4cfd03f70fdf3f433d30f7c3d00f73f13fc7ff1c0f733d
noncomputable def c359trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cfffef3f8ffec0cff3ef0f8f3efc08c02f008f0230f8cfe
noncomputable def c359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c359trl c359trr
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c359t⟩
theorem c359tlll_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tlll.values = true := by
  decide +kernel
theorem c359tllr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tllr.values = true := by
  decide +kernel
theorem c359tll_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3264) c359tlll c359tllr (by decide +kernel) c359tlll_closed c359tllr_closed
theorem c359tlr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tlr.values = true := by
  decide +kernel
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c359tll c359tlr (by decide +kernel) c359tll_closed c359tlr_closed
theorem c359trl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359trl.values = true := by
  decide +kernel
theorem c359trr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359trr.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c359trl c359trr (by decide +kernel) c359trl_closed c359trr_closed
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 3322381207
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c20ff4c02c0f73f100f40fd33c40f1c3c40310000c00c0c43f1
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033cffec0cf0cf0ffb0fe33fbc3e3f08c3e03fb3fe
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 4602381207
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c2c3083c2300b03d00080c233c40f1c3c40310000c00c0c403d
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cf003c033c0cc0cf0ffb0fe33fbc3e00f8c3e03fb3fe
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 5882381207
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c23f08c0200f703d0f080f1c3c40310000c00c0c4cf1
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cfc0cc00fc33c3fecffb0fef0f80fe33f8033
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 9722381207
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4331ccc4f31c0c4c310000c0000c7c31
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2300bc02330803dc3c4cf1f3c703d
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c363tll c363tlr
noncomputable def c363trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe03fb0fe33f8c3ecf08fc2ff0bc3e
noncomputable def c363trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f033cff8ffefffb00f
noncomputable def c363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c363trl c363trr
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363trl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363trl.values = true := by
  decide +kernel
theorem c363trr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363trr.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c363trl c363trr (by decide +kernel) c363trl_closed c363trr_closed
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 16122381207
noncomputable def c364tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f1c3c4cf10fc70310000c0000c40f1
noncomputable def c364tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f43fdcff40fd00f703d30f70fd
noncomputable def c364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c364tll c364tlr
noncomputable def c364trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe03fb0fe33f8c3e0f0b3c23f0bc3e
noncomputable def c364trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff033cff8ffefff80ff
noncomputable def c364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c364trl c364trr
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c364t⟩
theorem c364tll_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tll.values = true := by
  decide +kernel
theorem c364tlr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tlr.values = true := by
  decide +kernel
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c364tll c364tlr (by decide +kernel) c364tll_closed c364tlr_closed
theorem c364trl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364trl.values = true := by
  decide +kernel
theorem c364trr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364trr.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c364trl c364trr (by decide +kernel) c364trl_closed c364trr_closed
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 17402381207
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c23f08c0200f703d0f080f1c3c40310000c00c0c4cf1
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0cc0ffc3fc3fecffb0fef0f80fe33f8ffe
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 18682381207
noncomputable def c366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f133c7cf1cfc703103c7c000000c0000c70f1
noncomputable def c366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff4c020ff73fd3ff70fd33f7c3dc0f4c3d03f7cfd
noncomputable def c366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c366tll c366tlr
noncomputable def c366trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8ffe33fbcfe0ffbc3e03fbfc2cf08fc230fb0fe
noncomputable def c366trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3fc0cfc33f0fccff
noncomputable def c366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c366trl c366trr
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c366t⟩
theorem c366tll_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tll.values = true := by
  decide +kernel
theorem c366tlr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tlr.values = true := by
  decide +kernel
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c366tll c366tlr (by decide +kernel) c366tll_closed c366tlr_closed
theorem c366trl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366trl.values = true := by
  decide +kernel
theorem c366trr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366trr.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c366trl c366trr (by decide +kernel) c366trl_closed c366trr_closed
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 21242381207
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c20c00803c2300f430f1033c40f3d000c40fc00ff0003c00000330000cf000f31
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff333fcc0ff033fc03ff300cc0cfe00ff83f3e0ff08f03e0c3f800ff
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 5885581207
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc3c4cf100f70310000c0000c40f1
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc03c0cfc33f03330fbc3e00cc00f
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 18685581207
noncomputable def c369tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c369tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c369tll c369tlr
noncomputable def c369trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcfe3ffbffe30fbc3e3ff7ffd3008cfe
noncomputable def c369trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff30ffc3f03ffcff
noncomputable def c369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c369trl c369trr
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369tll_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tll.values = true := by
  decide +kernel
theorem c369tlr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tlr.values = true := by
  decide +kernel
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c369tll c369tlr (by decide +kernel) c369tll_closed c369tlr_closed
theorem c369trl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369trl.values = true := by
  decide +kernel
theorem c369trr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369trr.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c369trl c369trr (by decide +kernel) c369trl_closed c369trr_closed
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 1984789207
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03ccc2030b0c2c0cc03dc0f40310000c00c0c4c02
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 3264789207
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03ccc2030b0c2c0cc03dc0f40310000c00c0c4c02
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 4544789207
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fc0cc00f33080c2c308033000803dc0f40310000c00c0c4c02
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 5824789207
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f00cf0c2330b033300803dc0f40310000c00c0c40c2
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 8384789207
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00f0030830c2300cc003d300f73000000003000000c43002
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 9664789207
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f7c3100f70310000c0000c4c31
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f033003ccc2f0080c2c30bcc2
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 10944789207
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03f033003ccc2030b0c200cf002c0f4002c0c4000300003100f4c02
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part053
