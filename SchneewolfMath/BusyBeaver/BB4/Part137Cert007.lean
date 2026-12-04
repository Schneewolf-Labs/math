import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c208M : Machine 4 := unpackMachine4 16389283497
noncomputable def c208tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x760000355a17312000555687573000002d5075cc0000cb547573000032d5075cc0002512c75730000944b0c2e0000015100000000000c0075cc00000300311800000544075cc00000b54
noncomputable def c208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0xc41c080000555687020000035556985730b00055a815cc4400156a0475cc01555a49757300555692400000000c40130b3c00001004c45f000004010075c000368c4000700355a61
noncomputable def c208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 103082710376) c208tll c208tlr
noncomputable def c208trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x5dd5c0015315801d700354c561d730055a4919d5cc015692460075c0015315801d755569d325dd5d555a74c875cc0156922e0001c00035c4800000d56981e75730055a48b9730b0001203e
noncomputable def c208trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1730b00000f0f5cc4400007c9dd5dd0d55576a5cc44000481f9730b000009037577405555da800070d55576a0001c00da617800070155576a1d77405555da875dd0d55576a
noncomputable def c208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 412690526063702) c208trl c208trr
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2022929599502) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0xd55405550035400150000c0000), (unpackWindows 10 3 6 0x7577475dd5dd5c01d75cc45d5cc1d731730b0001c0000), c208t⟩
theorem c208tll_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tll.values = true := by
  decide +kernel
theorem c208tlr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tlr.values = true := by
  decide +kernel
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 103082710376) c208tll c208tlr (by decide +kernel) c208tll_closed c208tlr_closed
theorem c208trl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208trl.values = true := by
  decide +kernel
theorem c208trr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208trr.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 412690526063702) c208trl c208trr (by decide +kernel) c208trl_closed c208trr_closed
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2022929599502) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 16517283497
noncomputable def c209tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1ec000e782ac800139e0dd580001730f5600035ccdd58000d7319080000ea484200003a918bf000099000000000600f560000180ab200003a90f5600005cc
noncomputable def c209tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1ea00018380038003a92ab16004f1e40000064382000139e0e0b7560273c41000e01cf16407a8003c3162de000080400000032013d5809cf1040000e73c59
noncomputable def c209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953263584) c209tll c209tlr
noncomputable def c209trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaeea01cd9380038078b5601ea004d93abba801364e01ea01cd93807ace78db2aeeb39e36c8f56027882e3d5800260bb756000982edd5809e20baac58004f3e
noncomputable def c209trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x843a000120eac5800078f842000261daac58000483643a000120f75d8e73ae2ab2000261d80038e73ae23d7609ceb8b75d8273ae23d7639ceb899080009876
noncomputable def c209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 942095074) c209trl c209trr
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15174430) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739827300e6004c0018000), (unpackWindows 12 3 5 0xdd767aeebba80f58420c842ac86eac3d59562c0038000), c209t⟩
theorem c209tll_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tll.values = true := by
  decide +kernel
theorem c209tlr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tlr.values = true := by
  decide +kernel
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953263584) c209tll c209tlr (by decide +kernel) c209tll_closed c209tlr_closed
theorem c209trl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trl.values = true := by
  decide +kernel
theorem c209trr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trr.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 942095074) c209trl c209trr (by decide +kernel) c209trl_closed c209trr_closed
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 2) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15174430) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 16645283497
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe73800038269ce0000e080788003a29000e01be9240000defa4901e4000df40009006f7d000000000600f1500001803c54000d2f00000003201
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a920001a3c078806f53e000e01d25180038def8d201e200014380038003892525a0000e0800000643820000f7d0e080000df491e
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1293724681090) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bde01bc0018000), (unpackWindows 9 3 5 0xf1525a78aa2a4a5a769ce739c0038000), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1293724681090) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 18053283497
noncomputable def c211tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00703cc3f33fcc3c03f000c303003c33f0
noncomputable def c211tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbfc130cbc320f073c1c304cc1f304fc1
noncomputable def c211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c211tll c211tlr
noncomputable def c211trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3bc0e0c3b30ef3c8ff23ccbf3233cbff2
noncomputable def c211trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3ff33bfce300fc3f
noncomputable def c211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c211trl c211trr
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c211t⟩
theorem c211tll_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tll.values = true := by
  decide +kernel
theorem c211tlr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tlr.values = true := by
  decide +kernel
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c211tll c211tlr (by decide +kernel) c211tll_closed c211tlr_closed
theorem c211trl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211trl.values = true := by
  decide +kernel
theorem c211trr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211trr.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c211trl c211trr (by decide +kernel) c211trl_closed c211trr_closed
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 18693283497
noncomputable def c212tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00703cc3f33fcc3c03f000c303003c33f0
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbfc10ccb3320f073c1c304cc1f304fc1
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c212tll c212tlr
noncomputable def c212trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3830ecc38f0effc8c0e33cbcf23fcbc0e
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3fff38c33f0cfc3f
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tll.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trl.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 20485283497
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38071b51000038c6d4400a00718d80000000c8040798003b293cd40065ef0f3500034c400000000600f3500001803cd40035e9007a00038d8
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a9e000339c0038e319da9a920001a3e6a78000cb7000038da8780798071546000118d8e08079800050e000e000e6480038076a4e
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 4 3 5 0x1e679a80038000), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 21765299497
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe31c5939ce0000e0a6a70000d353cd40035c940798003c29000e01c716400b00718e053b40000804f3500034c400000000600f35000018001ec000e3800000003201
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26a70004aea9a920001a3c0038078b4e000038e2c780798071546000e38c6788079800050e53aa00026480000064382acce0000e09d598000382000118e0e080038003992
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2642344412034) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x14eabab301e73538f35566799ce739c0038000), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2642344412034) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 21765307497
noncomputable def c215tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9aac01c638007b00038e0556c000e38000b00718e053b80000600f3500034c400000000600f350000180acd4000060373500034c4
noncomputable def c215tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a9c000f1c40000e31c593cd438c71677350e31c595566000f0a40038071c593cd40035c97735000d72501e6000f0a66aa8071c59
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c215tll c215tlr
noncomputable def c215trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdcd401e2aea7b9c638daa9a9c00038d8f350078aba000e000e6480000e38b1e000118e0e08079800050e55660001438079c638daa
noncomputable def c215trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a920001a3c0038e319e23cf638c678b73d8e319e23cd438e2d5b7350e38b569ee601c55180038078b4e9aaa01e2d3a6aa80039e2
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32615372102) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0x1b9ecf3dcd559ee6aacc079cd4edcd479a80038000), c215t⟩
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tll.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlr.values = true := by
  decide +kernel
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trl.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trr.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32615372102) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 21765315497
noncomputable def c216tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x6ac01af7ec83f281af7ec83eeaabfa2b486a00035e883ee97bfa2b46b30003aebc3ee8003426400381994a706a680000600000000006001a2000006000e50003324072a00035e88
noncomputable def c216tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x308010e34003202186a17bfab6072a2abfab6086a2abfab606b317bfa3546b32abfa3540e9aabf5ad83f29fd57ec80e997bf5ad80039fad9f1872a17bfab60
noncomputable def c216tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7336338226888) c216tlll c216tllr
noncomputable def c216tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x72d57bfb0c186d57bfb0c13f0dfd564a13f0c1af64a16ae5fd564a13ee801390a93ee800b5485001dfad8c9972d4003446900016cf2c39001c199385186d400344696ae41af64a1
noncomputable def c216tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x6b32abd81456b3001391493ee97bd81456b317bd81453eeaabd81456b32ac591010e7d7bf6d296b317c5910186d6abfb0c13ee97c591013eeaac591010e7eabf6d29
noncomputable def c216tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7891645870273) c216tlrl c216tlrr
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 212151353) c216tll c216tlr
noncomputable def c216trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x1d6cf3e5a001dfb64c7e86d4000344e001c190283672d4000344e001cca53e5a001c0031a120000c9c1c1e00027960e0200001840e0200012960e020e34000100e00016c61c1e
noncomputable def c216trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0xe7d7b2950e0e7eab2950e86d6ab260e60e7c9c886ea0e7e2c886ea72d57b260e686d57b260e66ae5fd850d66ae41a250d63f0c1a250d63f0dfd850d672d6ab260e6
noncomputable def c216trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 995385504918) c216trll c216trlr
noncomputable def c216trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x72d62c8733286d62c8733272d49c873326ae6ac56b223f0eac56b2286d49c873323f0c0136b226ae57c56b2286d5fd5991686d41af991672d5fd599166ae40136b223f0d7c56b22
noncomputable def c216trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x7545fd57aff9945fd57aff9901fd58af775441af7aff99441af7aff75001af8af799001af8af774a8000262f7484000160f995c000160f9948000262f7501fd58af7
noncomputable def c216trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 995890132286) c216trrl c216trrr
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7890956949782) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7365869675869) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 7 0x1fd55b3eac55f16abf5efc1af7eb4ca50664013000c000), (unpackWindows 10 2 7 0x6b30fc33ee9ab986d5cb50e7c38d001c000), c216t⟩
theorem c216tlll_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlll.values = true := by
  decide +kernel
theorem c216tllr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tllr.values = true := by
  decide +kernel
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7336338226888) c216tlll c216tllr (by decide +kernel) c216tlll_closed c216tllr_closed
theorem c216tlrl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlrl.values = true := by
  decide +kernel
theorem c216tlrr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlrr.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7891645870273) c216tlrl c216tlrr (by decide +kernel) c216tlrl_closed c216tlrr_closed
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 212151353) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trll_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trll.values = true := by
  decide +kernel
theorem c216trlr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trlr.values = true := by
  decide +kernel
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 995385504918) c216trll c216trlr (by decide +kernel) c216trll_closed c216trlr_closed
theorem c216trrl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trrl.values = true := by
  decide +kernel
theorem c216trrr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trrr.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 995890132286) c216trrl c216trrr (by decide +kernel) c216trrl_closed c216trrr_closed
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7890956949782) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7365869675869) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 21765347497
noncomputable def c217tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x8ee01a366a03f201a366a096d0003466800381994a708f080035e8c0e5000332403ee80034264000000006001a2000006008e48000060082d00034668
noncomputable def c217tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x399ad9b108f091b39f4c96d29b3a6c00e991b35ad80e9a9b35ad882d11b3a6c096d11b3a6c03f219d366a03ee91b39eb43eea9b39eb482d29b3a6c0
noncomputable def c217tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9818728523424) c217tlll c217tllr
noncomputable def c217tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x8f0800ba0bd3f041a350d1001c19938513ee800b5485001d9ad889900016cd2c39831c0033449000000308010e3400320210000ca52c39971c0033449
noncomputable def c217tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x8f091bd7d3d3eea9bd7d3d0e7d1b36d210e7e9b36d213ee91bd7d3d971d1b360e1831e9b360e13f059d350d18f2d9d350d1831d1b360e1971e9b360e1
noncomputable def c217tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9838723813585) c217tlrl c217tlrr
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9829732294476) c217tll c217tlr
noncomputable def c217trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x1c1902836001cca53e5a00016c41c1e831c000242e971c000242e0e34000100e001c0031a1200001840e0200012960e0200026960e020000c9c1c1e
noncomputable def c217trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x3f051bd8efa8f2d1bd8efa971c1a384f6831d9d384f6971d9d384f60e7c5aa82ea0e7debe82ea001d9b64c7e0e7c19974963f0400b8eaa831c1a384f6
noncomputable def c217trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7898742362) c217trll c217trlr
noncomputable def c217trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x3f059b0691e8f2d9b0691e971c5d0970a3f0419a691e8f2c19a691e831debe970a971debe970a8f2e9bd8efa0e7d1a891060e7e9a89106831c5d0970a
noncomputable def c217trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x753d9d37acf853d9d37acf84bc000160f753c1a37acf853c1a37acf0e7d9ad75368f2c00b8f42971d1a8712e831e9a8712e971e9a8712e7484000160f
noncomputable def c217trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9010063896878) c217trrl c217trrr
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4331101064954) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9829732941117) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 7 0x19d35b369bd46f69b346cd9ad32941a3066400b000c000), (unpackWindows 10 2 7 0x8f2e5c7831e3c23f04fba0e7c38d001c000), c217t⟩
theorem c217tlll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlll.values = true := by
  decide +kernel
theorem c217tllr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tllr.values = true := by
  decide +kernel
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9818728523424) c217tlll c217tllr (by decide +kernel) c217tlll_closed c217tllr_closed
theorem c217tlrl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlrl.values = true := by
  decide +kernel
theorem c217tlrr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlrr.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9838723813585) c217tlrl c217tlrr (by decide +kernel) c217tlrl_closed c217tlrr_closed
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9829732294476) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trll.values = true := by
  decide +kernel
theorem c217trlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trlr.values = true := by
  decide +kernel
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7898742362) c217trll c217trlr (by decide +kernel) c217trll_closed c217trlr_closed
theorem c217trrl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trrl.values = true := by
  decide +kernel
theorem c217trrr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trrr.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9010063896878) c217trrl c217trrr (by decide +kernel) c217trrl_closed c217trrr_closed
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4331101064954) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9829732941117) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 21765395497
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf35001bad5000e01c7164f35000d7a501e6000f0a4f35001babd01ec000e38000b00718e000000000600f3500001803cd4000d3100000003201
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26a78000db79aaa00037bc0038078b4e000e38c678a6a4800068f000e000e6480000e38b1e00000190e08000463838201e600014380798071546
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14883929) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 4 3 5 0x1e679a80038000), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 2) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14883929) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 21765411497
noncomputable def c219tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1dc0000d1800074df8cf7ca074ca3df5d53c1d3280003251000003df6d91c0000000000c0074ca0000030000001f5cf0c0001d300d3df28
noncomputable def c219tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xf7d73d9400078cf7db4d1d328f7e33d5401d30000e029000000003100400005cf0c4011d328000d3c94000734f7db4d
noncomputable def c219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 120262513024) c219tll c219tlr
noncomputable def c219trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1d73c34c4801d37d73ca0e0001c00034c4800004518070200000345181c400000031070200000f0c41c0801d300000a0e
noncomputable def c219trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6633df5dbd32958cf7e35f00064d3df5dbd328900000d0f0074c00d12918000700381c4e0001c34514e09329534f7e35f
noncomputable def c219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 219683870) c219trl c219trr
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30068203633) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0xf7e38cf7cd3df3df5c345100345f8cf7d73c034f0003573c30000c0000), (unpackWindows 4 3 6 0x74c74ca0001c0000), c219t⟩
theorem c219tll_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tll.values = true := by
  decide +kernel
theorem c219tlr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tlr.values = true := by
  decide +kernel
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 120262513024) c219tll c219tlr (by decide +kernel) c219tll_closed c219tlr_closed
theorem c219trl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219trl.values = true := by
  decide +kernel
theorem c219trr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219trr.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 219683870) c219trl c219trr (by decide +kernel) c219trl_closed c219trr_closed
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 2) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30068203633) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 21765419497
noncomputable def c220tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7b56af8e0002c01c638007b00038e001ec06be38007b36af8e03cd406bd310f3536af4c400000000600f3500001803cd4000d310f3556af4c4
noncomputable def c220tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79d6afc29000e01c71640798003c2901e606bf0a4079b6afc293cd406d5e94f3536b57a5002d57c638000000032013cd40035e94f3556b57a5
noncomputable def c220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3009353952) c220tll c220tlr
noncomputable def c220trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79807154601e6d7c55180038003992000038e2c780003e38b1e00000190e080004638382000f57c71640000e31c590000f8c7164079800050e
noncomputable def c220trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a935ad6afe6a4800dabf9a9206d6afe6a4b6b5abf000e38c6788003be319e2000e01e2d38003b5f8b4e000f57e2d3a6a4800068f
noncomputable def c220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32705025350) c220trl c220trr
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996088921) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2b5ab6b5036af8c4718d5f16be201c6b57b6af035e00340018000), (unpackWindows 4 3 5 0x1e679a80038000), c220t⟩
theorem c220tll_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tll.values = true := by
  decide +kernel
theorem c220tlr_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tlr.values = true := by
  decide +kernel
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3009353952) c220tll c220tlr (by decide +kernel) c220tll_closed c220tlr_closed
theorem c220trl_closed : every (GhostNGram.checkLocal c220M c220S 2) c220trl.values = true := by
  decide +kernel
theorem c220trr_closed : every (GhostNGram.checkLocal c220M c220S 2) c220trr.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32705025350) c220trl c220trr (by decide +kernel) c220trl_closed c220trr_closed
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 2) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996088921) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 23173283497
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc0ff003cc0f00fcc3c03f000c303003c33f0
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cb3c13f07fc13307cc1c0040c1c3043c1
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c221tll c221tlr
noncomputable def c221trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e3c3bff2f03830e33cbcf2ccc8f32fcc8ff2
noncomputable def c221trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc0330fccff0f3b3ce033b0cef33bfce
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trl.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trr.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 23813283497
noncomputable def c222tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc0ff003cc0f00fcc3c03f000c303003c33f0
noncomputable def c222tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb3c13f07fc13307cc1f0040c1c3043c1
noncomputable def c222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c222tll c222tlr
noncomputable def c222trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e3c38c0ef03830ef3c8ff23ccbf3233cbff2
noncomputable def c222trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3330fccff0f3b3ce033b0cef33bfce
noncomputable def c222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c222trl c222trr
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c222t⟩
theorem c222tll_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tll.values = true := by
  decide +kernel
theorem c222tlr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tlr.values = true := by
  decide +kernel
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c222tll c222tlr (by decide +kernel) c222tll_closed c222tlr_closed
theorem c222trl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trl.values = true := by
  decide +kernel
theorem c222trr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trr.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c222trl c222trr (by decide +kernel) c222trl_closed c222trr_closed
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 24709283497
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f3c03c0fcf003f0000c3c030303c00ff0
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c8033203cc833c1f3ff000c13c3040fc1
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246780) c223tll c223tlr
noncomputable def c223trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00cf3ce3ff380f0e0ffc8f00e0cc38f0ce
noncomputable def c223trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff33fff3fff30ff3ff0f303ff03ffc3ff
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62403) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246780) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trl.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trr.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62403) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 25029283497
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x98e34617c000000003100400160034d3680002408d185f000097e34617c1d53000032d30000945f661640000000000c00754c000003001d574000f851001d60000d368
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1c34d355a800000d36961e0075400d331380007003696560000134da1c0801d500000c0e0001c00d3696400000d34da590000000c41c0800070000d512
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2014339717681) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x98517e38d1c01d500f45d3355d8400008cfc02610008e34700001f8d17c9c00008e345f2700002345f240d530b00000f0f0000117d9647c754c0003d12f
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2638e3461c000945f8d1870002408e3461c00097e38d18700986345f8d9c01d502345f7700985f8e38d1c02618e38e3470001e345f655c755d0008d187
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2615672365895) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2107001091) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0x238e37e38c08e345f8c00238d17d17d90d34c00d38e345f8d102344000f0000c0000), (unpackWindows 6 3 6 0x1d57401d51d53000090001c0000), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2014339717681) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2615672365895) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2107001091) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 25349283497
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c0fcf0ff3cffc00fc00ff0000c3c030303c3c03c
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00e0c3c833f20ffc803323c30433c103f040f32
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303f3cfcc0ff33ffccffce03c38f0ce3cf3b3033
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffff3ffc3fffcfffcf3ffcc3ffc3ffccffc0fff
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246015) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246015) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 2) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 2565315537
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x38c7564e738000382000e34e6934f46000372501e6000f4a40038071d596398000080407b00038e8002c01c63a00798069ca800000000600f3500001803cd4000d3100000003201
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa31c000183c07a0069667000e01ead3a8c70004eb201e601c55180038e319ea000e000e648079800050e63ba00026480000064382ecce0000e09dd98000382000118e8e080000e3ab1e
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2642344412034) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3100e201a40018000), (unpackWindows 11 3 5 0xc77407a3bb301e74638f46766799ce739c0038000), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2642344412034) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 1285355537
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c100304f0c1f0ff3c03cf03f3cffc03fc003f03cfc0c0f0000c3c0303c3c0fff0
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff380f0f3c338330e03c38f3ce0ffc830f20cfc803320cf343fcd03cc8f00e
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 2565355537
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c100304f0c1f0ff3c03cf03f3cffc03fc003f03cfc0c0f0000c3c0303c3c0fff0
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f3cf38ffce03c38f00e0cc38f0ce0cfc80f320c3c83fcd03f0433cd00cc83ff2
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 2) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 7685355537
noncomputable def c229tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc3c3f0333c0fcf000fc3cf30303c00c30000c3c030f30c0f0f0
noncomputable def c229tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3ff000c1f03f3ccfcf0ff3c03cf30f3cff003fc0cff03ffc3cf3c
noncomputable def c229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c229tll c229tlr
noncomputable def c229trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c833f200cc80f320c3c8ffc10cf340fc13f30433c10ff043fcd
noncomputable def c229trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffce03c3cf0ce3f338f3ce03c383f0e3c038fc0e0cc38ff0e
noncomputable def c229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c229trl c229trr
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c229t⟩
theorem c229tll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tll.values = true := by
  decide +kernel
theorem c229tlr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlr.values = true := by
  decide +kernel
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c229tll c229tlr (by decide +kernel) c229tll_closed c229tlr_closed
theorem c229trl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trl.values = true := by
  decide +kernel
theorem c229trr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trr.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c229trl c229trr (by decide +kernel) c229trl_closed c229trr_closed
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 8965355537
noncomputable def c230tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfba629140788003e29000f8a629140006298201002c01bdfc000000032010001ba60804f1500034bc9fe601b76a3f3500036b401e201a76a000000001803c540000603f3500036a48fe601b76a007b00037f0
noncomputable def c230tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ee98892000e000e248003e2988920000f7f0e08000006438200014c10e08078800050e000e01bf964f1f8dbba4dfcfe36ee934f1fee98a4d3c7f8a62937f3fe298a4dfcffba629340000defe59
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 953399877) c230tll c230tlr
noncomputable def c230trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9fe69dd3f88078a774fe28fe69dd3f8a3f9d314fe2fcfe36ee748078d314fe29fe74c53f8bf3f8d3b9d2fcffba62748f1f8d3b9d2fcff8a62748078806f53e000e01f2d18f1fe2989d23c7fba62748f1f8dbb9d2
noncomputable def c230trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x27f9b774c7f01e2ddd31fe3f9b774c7f8fe74c531fc0002774c1f01e34c531fe7f9d314c7f000e37be3ca3f9806d56e9fe601b55ba3f9806956e8fe6ddd3f8a7f9b774fe29fe601a55b80005314c1f
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32404623330) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14666526) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0xdbb1a77ba6314c37744ee94c506f7806f00da01a40018000), (unpackWindows 7 3 5 0x1f9fcf1fcff38fe603c40038000), c230t⟩
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tll.values = true := by
  decide +kernel
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tlr.values = true := by
  decide +kernel
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 953399877) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trl.values = true := by
  decide +kernel
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trr.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32404623330) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 2) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14666526) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 10245355537
noncomputable def c231tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c0c0f0f03c0f0f033cc3cf30000c3c03003cc000f0
noncomputable def c231tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3c3f03cfc3f3f0ff3c003f0333c3ccf03f3c0c3f0
noncomputable def c231tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3312) c231tlll c231tllr
noncomputable def c231tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x307ccfcf0ff3cffcf00f3cf3cf3fc0fff0fffc3c0fc
noncomputable def c231tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0433c13cf07f3c13f307fcc1fc3040cc10f30403c1
noncomputable def c231tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c231tlrl c231tlrr
noncomputable def c231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c231tll c231tlr
noncomputable def c231trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc8ffcdfff340c323cf37f3cd3ff07ffc10cf343fcd
noncomputable def c231trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf038fff23c0380c0e0cfc8f3f20fcc830f20f3c83ff2
noncomputable def c231trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c231trll c231trlr
noncomputable def c231trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3383f0e3fc3bff0e3cc3bf30eff038030e0cc380f0e
noncomputable def c231trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3c0f0f0fc3cff0ffcf38ffce3f33bfcce3cf3bffce
noncomputable def c231trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c231trrl c231trrr
noncomputable def c231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c231trl c231trr
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c231t⟩
theorem c231tlll_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tlll.values = true := by
  decide +kernel
theorem c231tllr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tllr.values = true := by
  decide +kernel
theorem c231tll_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3312) c231tlll c231tllr (by decide +kernel) c231tlll_closed c231tllr_closed
theorem c231tlrl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tlrl.values = true := by
  decide +kernel
theorem c231tlrr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tlrr.values = true := by
  decide +kernel
theorem c231tlr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c231tlrl c231tlrr (by decide +kernel) c231tlrl_closed c231tlrr_closed
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c231tll c231tlr (by decide +kernel) c231tll_closed c231tlr_closed
theorem c231trll_closed : every (GhostNGram.checkLocal c231M c231S 2) c231trll.values = true := by
  decide +kernel
theorem c231trlr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231trlr.values = true := by
  decide +kernel
theorem c231trl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c231trll c231trlr (by decide +kernel) c231trll_closed c231trlr_closed
theorem c231trrl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231trrl.values = true := by
  decide +kernel
theorem c231trrr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231trrr.values = true := by
  decide +kernel
theorem c231trr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c231trrl c231trrr (by decide +kernel) c231trrl_closed c231trrr_closed
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c231trl c231trr (by decide +kernel) c231trl_closed c231trr_closed
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 2) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 15365355537
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c100304f0c1f0ff3c03cf03f3cffc03fc003f03cfc0c0f0000c3c0303c3c0fff0
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f3cf38ffce03c38f00e0cc38f0ce0cfc80f320c3c83fcd0ff0433cd00cc83ff2
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 16645355537
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c100304f0c1f0ff3c03cf03f3cffc03fc003f03cfc0c0f0000c3c0303c3c0fff0
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff380f3f3c338330e03c38f3ce0ffc830f20cfc803320cf343fcd03cc8f00e
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 20485355537
noncomputable def c234tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f03cfc0fcf000fc0c3f03c3c00cf0000c3c030303c0ccf0
noncomputable def c234tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc13c307ccfcf0ff3cffcf00f3cf3c33fc3cff03ffc3c0fc
noncomputable def c234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c234tll c234tlr
noncomputable def c234trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf20cfc8033203cc830f23ff0433cd0cf040fc10ff043fcd
noncomputable def c234trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcfcce3cf38ffce0fc38ff0e3c038330e03c38f0ce
noncomputable def c234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c234trl c234trr
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c234t⟩
theorem c234tll_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tll.values = true := by
  decide +kernel
theorem c234tlr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tlr.values = true := by
  decide +kernel
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c234tll c234tlr (by decide +kernel) c234tll_closed c234tlr_closed
theorem c234trl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234trl.values = true := by
  decide +kernel
theorem c234trr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234trr.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c234trl c234trr (by decide +kernel) c234trl_closed c234trr_closed
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 2) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 21765355537
noncomputable def c235tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f003fc003f030fc3c3f03c3c0ccf0000c3c030303c0fcf0
noncomputable def c235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c307c3fcf3ff000c1f3cf3c0fcf3fc0fff0f00f3ccfc
noncomputable def c235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c235tll c235tlr
noncomputable def c235trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf20cfc8033203cc830f23ff0433cd0cf040fc10ff043fcd
noncomputable def c235trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcfcce3cf38ffce0fc38ff0e3c038330e03c38f0ce
noncomputable def c235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c235trl c235trr
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c235t⟩
theorem c235tll_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tll.values = true := by
  decide +kernel
theorem c235tlr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tlr.values = true := by
  decide +kernel
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c235tll c235tlr (by decide +kernel) c235tll_closed c235tlr_closed
theorem c235trl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trl.values = true := by
  decide +kernel
theorem c235trr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trr.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c235trl c235trr (by decide +kernel) c235trl_closed c235trr_closed
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 23045355537
noncomputable def c236tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0c3f03cfc0f0f0000c3c030303c003f0
noncomputable def c236tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0400c13c307c3fc3ffc3c03cf03f3cffc
noncomputable def c236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c236tll c236tlr
noncomputable def c236trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc830f2033c803320ff0433cd0ff340f32
noncomputable def c236trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfcf3ce3ff383f0e3c038330e03c38f0ce
noncomputable def c236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c236trl c236trr
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c236t⟩
theorem c236tll_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tll.values = true := by
  decide +kernel
theorem c236tlr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tlr.values = true := by
  decide +kernel
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c236tll c236tlr (by decide +kernel) c236tll_closed c236tlr_closed
theorem c236trl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236trl.values = true := by
  decide +kernel
theorem c236trr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236trr.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c236trl c236trr (by decide +kernel) c236trl_closed c236trr_closed
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 2) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 2565395537
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x38c7564e738000382000e34e6b34f5600037a501e6000f4a40038071d5963d8000080407b00038e8002c01c63a00798069ca800000000600f3500001803cd4000d3100000003201
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xab1e000183c07a8069667000e01ead3aac78004eb201e601c55180038e319ea000e000e648079800050e63fa00026480000064382ecce0000e09fd98000382000118e8e080000e3ab1e
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2642344412034) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3100e201a40018000), (unpackWindows 11 3 5 0xc7f407abfb301e7563cf56766799ce739c0038000), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 2) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2642344412034) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 15365395537
noncomputable def c238tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x82b9ac96a7877080037e8c52b86c96a7882b86c96a7852b9ac96a7852b80001a1082b80001a10000000006001e20000060052500001a100e600034648
noncomputable def c238tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xeec1bf5b0800401a372c800406c96ad80041ac96ad80ec24b592908ef06c96a988aa800d929042724b592908aaa4b592908ef1ac96a98
noncomputable def c238tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4565551125136) c238tlll c238tllr
noncomputable def c238tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x11b9344142a400d4851000000308010e3c003242100024b53441522c0000801525c00008010eedabf5b08770800d7f24770a4b57f24825c0000801
noncomputable def c238tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x8b064b548b942a400d48b98b0400d48b942a64b548b983146c93ca95315ac93ca98e846c94c718e85ac94c7153146c93ca98315ac93ca9
noncomputable def c238tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7543678049) c238tlrl c238tlrr
noncomputable def c238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1025536645896) c238tll c238tlr
noncomputable def c238trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x1840e020001a9a0e02831400d832553164b5832583164b583258e8400d52fd8e864b552fd001dfad8eed0f1e4b548f18e8400352fd531400d8325
noncomputable def c238trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x1d1b9766a42a40045c5e8b040045c5e001e4b5766a00024b6201e42a4004282e0e3c000100e001c0031e1200011b2201e001c192303e
noncomputable def c238trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 479858178) c238trll c238trlr
noncomputable def c238trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x42a649e5d168b0649e5d1683146a455065315aa455068315aa455060eedac984d60eec1a384e68e846a438a68e85aa438a60eec6c984d653146a45506
noncomputable def c238trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x8b05ac98ad742a46c98ad78b046c98ad742a5ac98ad70f1c1bf42b70f1c6bf42b742a4000160f42a40002e378b040002e370f1dabf42b7
noncomputable def c238trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7963173150) c238trrl c238trrr
noncomputable def c238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1038923233414) c238trl c238trr
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7965600961) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 2 7 0x1ac91b25abf1afc1bf46e64b5068c00d000c000), (unpackWindows 10 2 7 0xf1e0c553162c10eed0a98e8438f001c000), c238t⟩
theorem c238tlll_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tlll.values = true := by
  decide +kernel
theorem c238tllr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tllr.values = true := by
  decide +kernel
theorem c238tll_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4565551125136) c238tlll c238tllr (by decide +kernel) c238tlll_closed c238tllr_closed
theorem c238tlrl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tlrl.values = true := by
  decide +kernel
theorem c238tlrr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tlrr.values = true := by
  decide +kernel
theorem c238tlr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7543678049) c238tlrl c238tlrr (by decide +kernel) c238tlrl_closed c238tlrr_closed
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1025536645896) c238tll c238tlr (by decide +kernel) c238tll_closed c238tlr_closed
theorem c238trll_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trll.values = true := by
  decide +kernel
theorem c238trlr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trlr.values = true := by
  decide +kernel
theorem c238trl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 479858178) c238trll c238trlr (by decide +kernel) c238trll_closed c238trlr_closed
theorem c238trrl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trrl.values = true := by
  decide +kernel
theorem c238trrr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trrr.values = true := by
  decide +kernel
theorem c238trr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7963173150) c238trrl c238trrr (by decide +kernel) c238trrl_closed c238trrr_closed
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1038923233414) c238trl c238trr (by decide +kernel) c238trl_closed c238trr_closed
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7965600961) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1285435537
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c307cffc00307c3fcf03f003fc03ff0fff03cfc00ff03c3c00030f00c0c0f000fc3c03c
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf3cf38ffce03c38f00e0cc38f0ce0cfc80f320c3c83ffd03f0433fd00cc83ff2
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 2) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
