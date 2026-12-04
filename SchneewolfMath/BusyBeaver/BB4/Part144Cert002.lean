import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part144
noncomputable def c210M : Machine 4 := unpackMachine4 477348457
noncomputable def c210tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f30ff03030f0c3cc3f3000c0c30f0c0cf0
noncomputable def c210tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc33400dc03730d03c70f1c0c4c31ccc73f1
noncomputable def c210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c210tll c210tlr
noncomputable def c210trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c20f0b3023c080c2c008c020f373cd0008302
noncomputable def c210trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0f003300c30303383ce003830ecc38003
noncomputable def c210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c210trl c210trr
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c210t⟩
theorem c210tll_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tll.values = true := by
  decide +kernel
theorem c210tlr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tlr.values = true := by
  decide +kernel
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c210tll c210tlr (by decide +kernel) c210tll_closed c210tlr_closed
theorem c210trl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trl.values = true := by
  decide +kernel
theorem c210trr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trr.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c210trl c210trr (by decide +kernel) c210trl_closed c210trr_closed
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 541348457
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c40cdc33703100c0c3030300f1
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c30800e000cf023008302cc080c2
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 733348457
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc00e00cc0c2cc08f02c30b0cdc3c40cdc0c403030c0c0c03c4302
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 861348457
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c40cdc33703100c0c3030300f1
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c30800e00ccf023008302cc080c2
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 925348457
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302c3c40cdc33703100c0c3030300f1
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330cf0c23c0bf02030800e
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1053348457
noncomputable def c215tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2815744c000b755d130b562b979c06558ae5e702b562b979c00001755e66000281579b000000000600a828000180000a00010300562b979c0
noncomputable def c215tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2af32810150000dc56ac82b979e001500000a040000003281656aae5d132b5aab9744c2b2aae5d132acaab9744c2d6aae5d130ac82b979e0
noncomputable def c215tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24339117132) c215tlll c215tllr
noncomputable def c215tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x195672f3ac1ad59cbceb06b5af2f3ab10159cbceb04b5672f3ac1ab2bcbceac4b5af2f3ab1000bcbceac405af2f3ab12b2bcbceac595af2f3ab1
noncomputable def c215tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x860c0000c0ab545d5cd5d318c0000c0b0630000302ad500573574b545d5cd5d0150abab574b54015cd5d655005735759545d5cd5d
noncomputable def c215tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548622685) c215tlrl c215tlrr
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 45037333) c215tll c215tlr
noncomputable def c215trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2acaab9a6222d6aae69888002dd5a622016aae69888acaab9a6222b200001438002806e62264300000c0a18c0000302000179b8c08002815a622
noncomputable def c215trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1a0055d53990c5d57c2a0158000e0e80032af383a2b20055f0a990c0157c2aad6aae69888ac80000c2a643000030a8ac85d57c2a
noncomputable def c215trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1742326048290) c215trll c215trlr
noncomputable def c215trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb565d5c86a655975721a8b56015c86a655805721aab56015c86a8630abab978056000a86a6430002b97a18c000ae5e6430abab9780562aea86a
noncomputable def c215trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x64317572f8d90c015cbe32b217572f8eac85d5cbe3000cabaaf0cac8015cbe3ab20002b1caac82aeac720158002af0eac8015cbe3
noncomputable def c215trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2978120845418) c215trrl c215trrr
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28015162702) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3402419405570) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2eae015c572f755c0abaaf355d400280018000), (unpackWindows 22 3 5 0x218c3218ad6acad4b5ad5952b2a02d6ac81590ad58cab0b5600ac01518c1a18360c6318c00180028000), c215t⟩
theorem c215tlll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlll.values = true := by
  decide +kernel
theorem c215tllr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tllr.values = true := by
  decide +kernel
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24339117132) c215tlll c215tllr (by decide +kernel) c215tlll_closed c215tllr_closed
theorem c215tlrl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlrl.values = true := by
  decide +kernel
theorem c215tlrr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlrr.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548622685) c215tlrl c215tlrr (by decide +kernel) c215tlrl_closed c215tlrr_closed
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 45037333) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trll.values = true := by
  decide +kernel
theorem c215trlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trlr.values = true := by
  decide +kernel
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1742326048290) c215trll c215trlr (by decide +kernel) c215trll_closed c215trlr_closed
theorem c215trrl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trrl.values = true := by
  decide +kernel
theorem c215trrr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trrr.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2978120845418) c215trrl c215trrr (by decide +kernel) c215trrl_closed c215trrr_closed
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28015162702) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3402419405570) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 1117348457
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f133c7cf1f03303100c0c3030300f1
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c30800e00cff020c0b3023c080c2
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 1181348457
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3031ccc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0083cdcf34002cc340cdc3c73f1c0370cd
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0383c2cf0800e030b0c20c0b3023c08cc2
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf3330f38033cc380cec33b033
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 109348457
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf13033c0c00c303030c3031
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03030b0c200f8f02c334302cc0bf02
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 173348457
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03c30803e3c08302cc080c203340f1c3c4c0c00c0c30c0c70cd
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 237348457
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c0c3030300f1
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f0c200f8f02c008302cc080c2
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 301348457
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c0c3030300f1
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00f0c2cc08f02030803e
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 429348457
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c700c00c0c300030c0c
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f0c200f8f02c334302cc080c2
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 493348457
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33400dc0340cdc0c40f100c0c3030330f1
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03030b0c200fb302c008c020c08f02
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 557348457
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c03ec0f80c2cc08f02c30b0cdc3c40cdc0c403030c0c0c03c4302
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 749348457
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0c0b0cdc3c40cd3337c0cc0c7c3000c0c3030300f1
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33cfbf3e30cc03e0cf80c23c0bf02c30b33e
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 813348457
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3302f334302c337c0d0334ccd03c7031f0c7c3000c0c3030330f1
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330ccf3efcfbc330cf8c3ef0fb0c2fc080c200fb33e
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 877348457
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c40cdc33703100c0c3030300f1
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33030b0c200f8f02f008302cc0bf02
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 941348457
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c0c3030300f1
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03e30cc0c2cc08f02fc0b0c2
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 1069348457
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d03330cc00c0c303033031
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33030b0c200fb302000b0020c08f02
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 1133348457
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c30803e3c08302cc080c203340f1c3c4c0c00c0c30c0c70cd
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 125348457
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc0c40f1c3c4c0c00c0c300030031
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c03e030c0c20c0b3023c0b0c2
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 189348457
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c400d033703100c0c3030300f1
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3c30803e030cf02c008302cc080c2
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 253348457
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30c03e030c0c2cc08f02c30b0cdc3c40cdc0c403030c0c0c03c4302
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 445348457
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3334ccf130334c0f1300c400f1033c4330c0c033300c0ccc00030cc0c00330cccc3330c
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccc33030c0cc3c0cfb003e00cf800c333308c0c20330b330200c08330200308003e
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 2) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 509348457
noncomputable def c235tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f33ff03030f0c33c3cf000c0c303cc0ff0
noncomputable def c235tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc33700d0c3730d03c70f10cc73313cc73f1
noncomputable def c235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c235tll c235tlr
noncomputable def c235trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c20f0b3023c080c2c008c02cf34fcd0008302
noncomputable def c235trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f0c3330c3c303f83fe00f833eccf80c3
noncomputable def c235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c235trl c235trr
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c235t⟩
theorem c235tll_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tll.values = true := by
  decide +kernel
theorem c235tlr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tlr.values = true := by
  decide +kernel
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c235tll c235tlr (by decide +kernel) c235tll_closed c235tlr_closed
theorem c235trl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235trl.values = true := by
  decide +kernel
theorem c235trr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235trr.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c235trl c235trr (by decide +kernel) c235trl_closed c235trr_closed
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 573348457
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30c03e030c0c2cc08f02c30b0cdc3c40cdc0c403030c0c0c03c4302
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 765348457
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03e03cc0c2cc08f02c30b0cdc3c40cdc0c403030c0c0c03c4302
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 1085348457
noncomputable def c238tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff30300c0cf300ff0000c330300cfc03ff0
noncomputable def c238tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c08cfcd0cc08c3cd003c40ff1303340fcd
noncomputable def c238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c238tll c238tlr
noncomputable def c238trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fb003e003f80fc23030803c230f08cfc2
noncomputable def c238trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fccc3f303fccc0f3c0ff80ffec3ff803f3
noncomputable def c238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c238trl c238trr
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c238t⟩
theorem c238tll_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tll.values = true := by
  decide +kernel
theorem c238tlr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tlr.values = true := by
  decide +kernel
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c238tll c238tlr (by decide +kernel) c238tll_closed c238tlr_closed
theorem c238trl_closed : every (GhostNGram.checkLocal c238M c238S 2) c238trl.values = true := by
  decide +kernel
theorem c238trr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238trr.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c238trl c238trr (by decide +kernel) c238trl_closed c238trr_closed
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 2) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1149348457
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0340cd3fc43f1cfc7ff103c7cccc0c4c0c00c0c3033330f1
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cf0c2fc080c200f8302cc08c02000b002f008f02
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 1213348457
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc2c30b302c3343023c080f1c3c4c0c00c0c30c0c40cd
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff303cf0f30fcf0fe0ff803ecf08fc203fb3fe
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 64708457
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c33c080c30c080cdc33730203c4031c0c400c00c0c3030330f1
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 128708457
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f1003403100c0c303033031
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c003030f302000b0020c08f02
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 195908457
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c33c08302cc0800e03340f1c3c4c0c00c0c30c0c70cd
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 199108457
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c300380c3cc0b0cd0c08f02c3c703103c4c0c00c0c3000c40cd
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 202308457
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30c003030cf020c0b302003b0cdc3c40cdc0c403030c0c0c03c4002
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 205508457
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30c003030cf020c0b302003b0cdc3c40cdc0c403030c0c0c03c4002
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 211908457
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c4c0c00c303030c3c0c
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3fc0800e030f30203370cd0c08f02
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 215108457
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c300380c3cc0b0cd0c08f02c3c703103c4c0c00c0c3000c40cd
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 218308457
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c0c3030300f1
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c003030cf02c008302cc0800e
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 221508457
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c0c3030300f1
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030c00e0c0b3023c08003
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 227908457
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c33c08302cc0803e03340f1c3c4c0c00c0c30c0c70cd
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 231108457
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc334cf103c70f1f3c7c0cc0c7c3000c0c303030c31
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3ccf8f3efcfbf0200fb302f3343023c0833e
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 234308457
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c40cdc33703100c0c3030300f1
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030c03e0c0b3023c08003
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 237508457
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c40cdc33703100c0c3030300f1
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30cc03030c03e0c0b3023c08003
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 243908457
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1f330c0c33300f000c0c30c3c3031
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c3000ff0200fb003cc0bc020c0800203370cd3008f02
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 247108457
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c33c08302cc0803e03340f1c3c4c0c00c0c30c0c70cd
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 253508457
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c33c08302cc0803e03340f1c3c4c0c00c0c30c0c70cd
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 1536708457
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c00f3c08302cc080c303340f1c3c4c0c00c0c30c0c70cd
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 2816708457
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c3cc0b0cd0c08f02c3c703103c4c0c00c0c3000c40cd
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 4096708457
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c3c30cf020c0b302000f0cdc3c40cdc0c403030c0c0c03c4002
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 5376708457
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c33c08302cc0800303340f1c3c4c0c00c0c30c0c70cd
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 7936708457
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c4c0c00c303030c3c0c
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc080c3c30f30203370cd0c08f02
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 9216708457
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c3cc0b0cd0c08f02c3c703103c4c0c00c0c3000c40cd
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 10496708457
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c0c3030300f1
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c3c30cf02c008302cc08003
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 11776708457
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c3c30c003cc08f02c00f0cdc3c40cdc0c403030c0c0c03c4302
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 14336708457
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03f3c08302cc080c303340f1c3c4c0c00c0c30c0c70cd
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 16896708457
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c0c3030300f1
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30c0030c0b3023c0b003
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 18176708457
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c0c3030300f1
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f003cc08f02000cc03
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 20736708457
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1f330c0c33300f000c0c30c3c3031
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c300ff003fc08003030c302cc08c0203370cdf008f02
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 22016708457
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03f3c08302cc080c303340f1c3c4c0c00c0c30c0c70cd
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 23296708457
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0c3c30c0c2cc08f02c30b0cdc3c40cdc0c403030c0c0c03c4302
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 24576708457
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03f3c08302cc080c303340f1c3c4c0c00c0c30c0c70cd
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 384708457
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c0f10cc33330c300c733300c0300330000c330300ccc3300c
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc33330f33020030cc0c3333340302333c4c0cd033343302
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 477508457
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30ccc3fc3ff03033f3033c3c3000c0c303cc3cf0
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc0340f1c3c73f10cc733100c703130c4f31
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc08002c008c020f373cd03370cd3334fcd
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3cf0f303030f0c3c00cc030c3b30e000c303
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 509508457
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30ccc3fc3ff03033f3033c3c3000c0c303cc3cf0
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d0c340f1c3c73f10cc733100c703130c4f31
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc08002c008c020f373cd03370cd3334fcd
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3cf0c0c3c30ccc3c00c3030cfb33e000f303
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 512708457
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30f302c3343023c080f1c3c4c0c00c0c30c0c40cd
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 1856708457
noncomputable def c277tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc3fc0c0c3c30f3000c0c300cc0cf0
noncomputable def c277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700dcc370f1c0c733103c73f1
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c277tll c277tlr
noncomputable def c277trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033c08003c00c3020f373cd300b302
noncomputable def c277trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f3c3003f0c3cc0cf03030c3c3
noncomputable def c277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c277trl c277trr
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c277t⟩
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tll.values = true := by
  decide +kernel
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tlr.values = true := by
  decide +kernel
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277trl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trl.values = true := by
  decide +kernel
theorem c277trr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trr.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c277trl c277trr (by decide +kernel) c277trl_closed c277trr_closed
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 3136708457
noncomputable def c278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdcfc700dcc340f1c0c4331ccc70f1
noncomputable def c278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c278tll c278tlr
noncomputable def c278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033c08003c00c3020f373cd300b302
noncomputable def c278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f3c3003f0c3cc0cf03030c3c3
noncomputable def c278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c278trl c278trr
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c278t⟩
theorem c278tll_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tll.values = true := by
  decide +kernel
theorem c278tlr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tlr.values = true := by
  decide +kernel
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c278tll c278tlr (by decide +kernel) c278tll_closed c278tlr_closed
theorem c278trl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trl.values = true := by
  decide +kernel
theorem c278trr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trr.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c278trl c278trr (by decide +kernel) c278trl_closed c278trr_closed
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 4416708457
noncomputable def c279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d03373f1ccc40f1c3c700d
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c279tll c279tlr
noncomputable def c279trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033c08003c00c302cf34002300b302
noncomputable def c279trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f3c3003f0c3cc0cf03030c3c3
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c279t⟩
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tll.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tlr.values = true := by
  decide +kernel
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279trl.values = true := by
  decide +kernel
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279trr.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 5696708457
noncomputable def c280tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c280tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d03373f1ccc40f1c3c700d
noncomputable def c280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c280tll c280tlr
noncomputable def c280trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00f302cf34c020c08f02
noncomputable def c280trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f3c3003f0c3cc0cf03030c3c3
noncomputable def c280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c280trl c280trr
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c280t⟩
theorem c280tll_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tll.values = true := by
  decide +kernel
theorem c280tlr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tlr.values = true := by
  decide +kernel
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c280tll c280tlr (by decide +kernel) c280tll_closed c280tlr_closed
theorem c280trl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280trl.values = true := by
  decide +kernel
theorem c280trr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280trr.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c280trl c280trr (by decide +kernel) c280trl_closed c280trr_closed
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 8256708457
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f0c0c0f3330c3f033030cc3c30fc08cfcd0cc08cccd003c4c0cd30f343303
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 9536708457
noncomputable def c282tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf0cccc33f30cc3c03c30000c03030cc0c33c30
noncomputable def c282tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1330c4c33133cc40031cffc0300c0f030c031
noncomputable def c282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c282tll c282tlr
noncomputable def c282trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc030cc083f020000ccfcd30334cccd30f340302
noncomputable def c282trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3330cc3c333f0cc0c30cc0c3f030030c0cc3
noncomputable def c282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c282trl c282trr
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c282t⟩
theorem c282tll_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tll.values = true := by
  decide +kernel
theorem c282tlr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tlr.values = true := by
  decide +kernel
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c282tll c282tlr (by decide +kernel) c282tll_closed c282tlr_closed
theorem c282trl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trl.values = true := by
  decide +kernel
theorem c282trr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trr.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c282trl c282trr (by decide +kernel) c282trl_closed c282trr_closed
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 10816708457
noncomputable def c283tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c283tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdcc340cdc3373f1ccc40f1c3c700d
noncomputable def c283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c283tll c283tlr
noncomputable def c283trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033c08003c00c302000b002300b302
noncomputable def c283trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f3c3003f0c3cc0cf03030c3c3
noncomputable def c283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c283trl c283trr
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c283t⟩
theorem c283tll_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tll.values = true := by
  decide +kernel
theorem c283tlr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tlr.values = true := by
  decide +kernel
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c283tll c283tlr (by decide +kernel) c283tll_closed c283tlr_closed
theorem c283trl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283trl.values = true := by
  decide +kernel
theorem c283trr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283trr.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c283trl c283trr (by decide +kernel) c283trl_closed c283trr_closed
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 12096708457
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d03373f1ccc40f1c3c700d
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00f302cf34c020c08f02
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f3c3003f0c3cc0cf03030c3c3
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 14656708457
noncomputable def c285tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c285tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d03373f1ccc40f1c3c700d
noncomputable def c285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c285tll c285tlr
noncomputable def c285trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00f302cf34c020c08f02
noncomputable def c285trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff3c300ff0c3cc0cf03030c3c3
noncomputable def c285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c285trl c285trr
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c285t⟩
theorem c285tll_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tll.values = true := by
  decide +kernel
theorem c285tlr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tlr.values = true := by
  decide +kernel
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c285tll c285tlr (by decide +kernel) c285tll_closed c285tlr_closed
theorem c285trl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285trl.values = true := by
  decide +kernel
theorem c285trr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285trr.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c285trl c285trr (by decide +kernel) c285trl_closed c285trr_closed
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 17216708457
noncomputable def c286tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c286tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d03373f1ccc40f1c3c700d
noncomputable def c286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c286tll c286tlr
noncomputable def c286trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00f302cf34c020c08f02
noncomputable def c286trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff3c300ff0c3cc0cf03030c3c3
noncomputable def c286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c286trl c286trr
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c286t⟩
theorem c286tll_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tll.values = true := by
  decide +kernel
theorem c286tlr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tlr.values = true := by
  decide +kernel
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c286tll c286tlr (by decide +kernel) c286tll_closed c286tlr_closed
theorem c286trl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286trl.values = true := by
  decide +kernel
theorem c286trr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286trr.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c286trl c286trr (by decide +kernel) c286trl_closed c286trr_closed
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 18496708457
noncomputable def c287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d03373f1ccc40f1c3c700d
noncomputable def c287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c287tll c287tlr
noncomputable def c287trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00f302cf34c020c08f02
noncomputable def c287trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff3c300ff0c3cc0cf03030c3c3
noncomputable def c287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c287trl c287trr
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c287t⟩
theorem c287tll_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tll.values = true := by
  decide +kernel
theorem c287tlr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tlr.values = true := by
  decide +kernel
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c287tll c287tlr (by decide +kernel) c287tll_closed c287tlr_closed
theorem c287trl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287trl.values = true := by
  decide +kernel
theorem c287trr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287trr.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c287trl c287trr (by decide +kernel) c287trl_closed c287trr_closed
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 21056708457
noncomputable def c288tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff00c03330f0cf3c333f0cccc33f30000c33030cf0c000f0
noncomputable def c288tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0d30c3400f100fc4c00d330c4c3310c3303ccc300c4cf31
noncomputable def c288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c288tll c288tlr
noncomputable def c288trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30033300c33020fc08c00333f34300230334cccd30f343c02
noncomputable def c288trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcc3c333f0c003f0fc0cc0c330c0c330333c0cccc3
noncomputable def c288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c288trl c288trr
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c288t⟩
theorem c288tll_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tll.values = true := by
  decide +kernel
theorem c288tlr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tlr.values = true := by
  decide +kernel
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c288tll c288tlr (by decide +kernel) c288tll_closed c288tlr_closed
theorem c288trl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288trl.values = true := by
  decide +kernel
theorem c288trr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288trr.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c288trl c288trr (by decide +kernel) c288trl_closed c288trr_closed
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 22336708457
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f0c0c3f3330c3f033030cc3c30fc08cfcd0cc08cccd003c4c0cd30f343303
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 23616708457
noncomputable def c290tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c290tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f3700d03c70f1cfc730d
noncomputable def c290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c290tll c290tlr
noncomputable def c290trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c003c00cc03030b0c20c0b3023c08cc2
noncomputable def c290trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cfc3c33c0c0c3c30f3c3
noncomputable def c290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c290trl c290trr
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c290t⟩
theorem c290tll_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tll.values = true := by
  decide +kernel
theorem c290tlr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tlr.values = true := by
  decide +kernel
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c290tll c290tlr (by decide +kernel) c290tll_closed c290tlr_closed
theorem c290trl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290trl.values = true := by
  decide +kernel
theorem c290trr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290trr.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c290trl c290trr (by decide +kernel) c290trl_closed c290trr_closed
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 24896708457
noncomputable def c291tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c291tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdcc340cdc3373f1ccc40f1c3c700d
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c291tll c291tlr
noncomputable def c291trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c00cc030c0cf023008302cc08003
noncomputable def c291trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cfc3c3030f0c3330f3c3
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c291t⟩
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tll.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tlr.values = true := by
  decide +kernel
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291trl.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291trr.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 704708457
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cf302c3343023c080f1c3c4c0c00c0c30c0c40cd
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 835908457
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c4c0c00c303030c3c0c
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3fc08c0e03cf30203370cd0c08f02
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 839108457
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f33c08302cc08c0e03340f1c3c4c0c00c0c30c0c70cd
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 842308457
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c40cdc33703100c0c3030300f1
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0e0c0b3023c08033
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 845508457
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b302303b0cdc3c40cdc0c403030c0c0c03c4c02
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 851908457
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c700c00c0c300030c0c
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccc0e03cf30203370cd0c08f02
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 855108457
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33400dc0340cdc0c40f100c0c3030330f1
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3cc08f02c008c020c08c0e
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 858308457
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080cdc334002c0c40f100c0c3030330f1
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3003b00e0c0b3023c08c0e
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 867908457
noncomputable def c300tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c300tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf33700dc0c40f1c3c40cd
noncomputable def c300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c300tll c300tlr
noncomputable def c300trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8f02fc08c3ef0083023f37fcd300b302
noncomputable def c300trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fccffe3cfbf3e33fb033
noncomputable def c300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c300trl c300trr
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c300t⟩
theorem c300tll_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tll.values = true := by
  decide +kernel
theorem c300tlr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tlr.values = true := by
  decide +kernel
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c300tll c300tlr (by decide +kernel) c300tll_closed c300tlr_closed
theorem c300trl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300trl.values = true := by
  decide +kernel
theorem c300trr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300trr.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c300trl c300trr (by decide +kernel) c300trl_closed c300trr_closed
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 871108457
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc334cf103c70f1f3c7c0cc0c7c3000c0c303033c31
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3ccf8f3efcfbf0230fb302f3343023c0833e
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 874308457
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3c40cdc33703100c0c3030300f1
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c08c3e
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 877508457
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3c40cdc33703100c0c3030300f1
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0cfc3303cff020c0b3023c08c3e
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 883908457
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3340f1c3c400d03330cc00c0c303033031
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3cc08f02c008c020c08c3e
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 887108457
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f33c08302cc08c3e03340f1c3c4c0c00c0c30c0c70cd
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 2176708457
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c4c0c00c303030c3c0c
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ffc080f3c3cf30203370cd0c08f02
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 3456708457
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ccc0f3c08302cc080f303340f1c3c4c0c00c0c30c0c70cd
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 4736708457
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c40cdc33703100c0c3030300f1
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff0cc0f3c3cc033cc08f02fc08c33
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 6016708457
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302c3c40cdc33703100c0c3030300f1
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f3c3ccc333c0bf02c0cfc33
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 8576708457
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c700c00c0c300030c0c
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f3c3cf30203370cd0c08f02
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 9856708457
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xb002c0340cdc3340f1c3c4c0c00c0c30c0c400d
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ccc0f30cfc3303cff0200cf302f0083023c0b033
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 12416708457
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080cdc334302c0c40f100c0c3030330f1
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f0f3003f00f30cfc33fc08033c0cc0f3
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 17536708457
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3c40cdc33703100c0c3030300f1
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cf033cc08f02fc08c33
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 18816708457
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0f3c3cff02cc08f02f0cf0cdc3c40cdc0c403030c0c0c03c4302
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 21376708457
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3340f1c3c400d03330cc00c0c303033031
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f330fcc33f0cc0f33c0bf02c008302cc08033
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 22656708457
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ccc3f3c08302cc080f303340f1c3c4c0c00c0c30c0c70cd
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 25216708457
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c080f3c334302cc080f1c3c4c0c00c0c30c0c40cd
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcff30fcf3f330fccff
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 1024708457
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc433cc0ff30c03103fc03ff0000c330300cfc0300c
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff333fccc0f300fccc3f30cc080f0230f340fcd33f343f02
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 1088708457
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc4cf103c70f1f3c4cccf330c0c00c0c30f033031
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cff02cc08f02c0ccc02f0080cdffc700dc334302
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 2432708457
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd303003100c0c300033031
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf03cf0f3033f3c2cc08f020f08fc2
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 3712708457
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30020c0b0cd00340cd000b03103c4c0c00c0c3000c70f1
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf03cf0f3003f3c23f0b0c23c080c20f08033
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 6272708457
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c080cdc334302c0c40f100c0c3030330f1
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f0f3003c0cf3f08033c3083c2cf080f3
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 8832708457
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd033c4ccf1003c7330c300c4c0f1cc03333300c0300330000c330300ccc0330c
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccf333ccc0f3033cc00cfccf0803c20cf083302333340302ccc0800f3
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 11392708457
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302c3c40cdc33703100c0c3030300f1
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0f3033cfc23c083c2cf080f3
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 15232708457
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302c3c40cdc33703100c0c3030300f1
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0f303fcfc23c083c2cf080f3
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 21632708457
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcd30f340fcd03fc4c031003c4c0cd0cf303ff00c03033f0000c3303003fc03fcc
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff303fc0ff333fcc03ff00fcc3fc2303cc33c203c083f0203f08c3f3
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 22912708457
noncomputable def c327tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f33303103c7c0c00c0c303030ccc
noncomputable def c327tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33700d0334ff1f3c43f1cfc7ff1
noncomputable def c327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c327tll c327tlr
noncomputable def c327trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08cc2f308f02f008302cc0bf02
noncomputable def c327trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fc0f33f0bfc2c0cf0f3
noncomputable def c327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c327trl c327trr
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c327t⟩
theorem c327tll_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tll.values = true := by
  decide +kernel
theorem c327tlr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tlr.values = true := by
  decide +kernel
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c327tll c327tlr (by decide +kernel) c327tll_closed c327tlr_closed
theorem c327trl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327trl.values = true := by
  decide +kernel
theorem c327trr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327trr.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c327trl c327trr (by decide +kernel) c327trl_closed c327trr_closed
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 24192708457
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302c3c40cdc33703100c0c3030300f1
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0f303fcfc23c083c2cf080f3
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 2496708457
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3343cdc3c400d03343ccc0c4c0c00c0c3003300f1
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf0fcf3f33fcc03303cf302c0083023c0b0f3
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 3776708457
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc3c40cdc33703100c0c3030300f1
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcfccff30f3f0f3cc08f0203cc3f3
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 6336708457
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080cdc334302c0c40f100c0c3030330f1
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c00f033c3cf0fcf3f300cc0f3c3ccff3
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part144
