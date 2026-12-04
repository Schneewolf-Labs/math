import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c708M : Machine 4 := unpackMachine4 2773159217
noncomputable def c708tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x186236a15da54e0e6188da857695380006236a15da54e073988da857695388ce6236a15da54e001ce8da857695383a33a36a15da54e233a33800056a1200000000000000c0073a33800056a1200000076a15da54e188ce8da85769538
noncomputable def c708tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x6233a30056a15ce4e8ce30000001d416233920004215ca401ce8c015a857393a33a30056a15ce401ce8c000000e15000007000003385401ce300000005018ce48a00001085e233881c000000501000000000003140400000215da5581d
noncomputable def c708tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1756835801774593336) c708tlll c708tllr
noncomputable def c708tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x1862315a85739d4e6188c56a15ce7500062315a85739d473988c56a15ce758ce62315a85739d4e6183056a15dd6961860c15a85775a633983056a15dd6900060c15a85775a473983056a15dd6901860c15a85775a4e8ce8c000000e75
noncomputable def c708tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0xe8ce6215da5588d623398857695623586233a15da5588d000018857695623401ce6215da5588d8ce8ce857695623406233a15da5588d62339200015a2a1400073a15da5588d1ce8ce8576956234e6233a15da5588d
noncomputable def c708tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1756835711120952949) c708tlrl c708tlrr
noncomputable def c708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1769044664998448733) c708tll c708tlr
noncomputable def c708trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x1ce8ce00001d8cca33a33800007633239229e0000004058e8ce20000015a1e0001ce0000058cc986186215da5588d3a33880000001c0806186215da5588d1ce618857695623633986215da5588d3986188576956234000000000314702
noncomputable def c708trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x6233804215e34a3988ce0108578d28061861a857763323986186a15dd8cc9861861a857763320006186a15dd8cc8739861a857763320073986a15dd8cc8e8ce61a857763326233986a15dd8cca339861a85776332
noncomputable def c708trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 6710978110258) c708trll c708trlr
noncomputable def c708trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x73986a15da315ce8ce61a85768c578ce8ce000000200c000738000000c0f0000186a15da315ce6233856a15da8e6188ce15a8576a3a33a33856a15da8e0001ce15a8576a3873a33856a15da8e0188ce15a8576a3873a338000000803
noncomputable def c708trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x2339228000015e6b8ce8ce000010321c062338015a8525f3988ce0056a1497d862338015a8525f0186186a15da315ce61861a85768c570006186a15da315c739861a85768c578ce6186a15da315d861861a85768c57
noncomputable def c708trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1769041755232439383) c708trrl c708trrr
noncomputable def c708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1757023430585475914) c708trl c708trr
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 428952839870605) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0x56a10004216a15da00015a15a857000010000005000003000000), (unpackWindows 30 4 6 0x6186233986230186238ce6231ce6230006236233a33a33a30073a36186183986180186188ce6181ce6180006186233983a33980073980000186233926188ce3988ce0188ce8ce8ce1ce8ce0001ce8ce48a3a3388000007000000), c708t⟩
theorem c708tlll_closed : every (GhostNGram.checkLocal c708M c708S 3) c708tlll.values = true := by
  decide +kernel
theorem c708tllr_closed : every (GhostNGram.checkLocal c708M c708S 3) c708tllr.values = true := by
  decide +kernel
theorem c708tll_closed : every (GhostNGram.checkLocal c708M c708S 3) c708tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1756835801774593336) c708tlll c708tllr (by decide +kernel) c708tlll_closed c708tllr_closed
theorem c708tlrl_closed : every (GhostNGram.checkLocal c708M c708S 3) c708tlrl.values = true := by
  decide +kernel
theorem c708tlrr_closed : every (GhostNGram.checkLocal c708M c708S 3) c708tlrr.values = true := by
  decide +kernel
theorem c708tlr_closed : every (GhostNGram.checkLocal c708M c708S 3) c708tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1756835711120952949) c708tlrl c708tlrr (by decide +kernel) c708tlrl_closed c708tlrr_closed
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 3) c708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1769044664998448733) c708tll c708tlr (by decide +kernel) c708tll_closed c708tlr_closed
theorem c708trll_closed : every (GhostNGram.checkLocal c708M c708S 3) c708trll.values = true := by
  decide +kernel
theorem c708trlr_closed : every (GhostNGram.checkLocal c708M c708S 3) c708trlr.values = true := by
  decide +kernel
theorem c708trl_closed : every (GhostNGram.checkLocal c708M c708S 3) c708trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 6710978110258) c708trll c708trlr (by decide +kernel) c708trll_closed c708trlr_closed
theorem c708trrl_closed : every (GhostNGram.checkLocal c708M c708S 3) c708trrl.values = true := by
  decide +kernel
theorem c708trrr_closed : every (GhostNGram.checkLocal c708M c708S 3) c708trrr.values = true := by
  decide +kernel
theorem c708trr_closed : every (GhostNGram.checkLocal c708M c708S 3) c708trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1769041755232439383) c708trrl c708trrr (by decide +kernel) c708trrl_closed c708trrr_closed
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 3) c708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1757023430585475914) c708trl c708trr (by decide +kernel) c708trl_closed c708trr_closed
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 3) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 428952839870605) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 2805159217
noncomputable def c709tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x60c8556d3703881c0000140400078556d3385ce32155b4dc2538c8556d3703a538015b8481c94e0056e1200000000000c00a78e0056e1202a538015b8480c7108556d328
noncomputable def c709tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x175ce55b4e3319573956d38cc4000055b4d81d0173956d38cc4c5ce55b4e3311ce9400003854c72500000e1531c400000140400000000c50140a780000385400070000ce15
noncomputable def c709tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127045132616961) c709tlll c709tllr
noncomputable def c709tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x102a515b84e5594e30000571b4c72515b8553938c7156d38d05831c55b4e34140a7856e154e502a515b855393a53956d38cc5c94e55b4e3310006156d38cc473a515b85539
noncomputable def c709tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2a55d56d33a34c5d755b4ce8d5d75d56d33a3655d755b4ce8d38c5d56d33a35831755b4ce8d01831b85571b4c7100056ca850005d56d33a3405d755b4ce8d
noncomputable def c709tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408521956220013) c709tlrl c709tlrr
noncomputable def c709tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 186153910461233) c709tll c709tlr
noncomputable def c709trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x183176d38d73a0175db4e35ce801ce000165320005db4e35ce8e3176d38d73a0000000c51c09e38800015b1e7255d56d33a35e3880000070294e2000001c0a538800015b1e
noncomputable def c709trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x60c700005950873a56d38d73a31c95b4e35ce8e31c000165423a55db4e35ce9c9576d38d73a5d75db4e35cea55d76d38d73a2a55db4e35ce902a56d38d73a
noncomputable def c709trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 217529041082170) c709trll c709trlr
noncomputable def c709trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xe94e00000803725380000200ce31c6e155b9660c71b8556e58a78e0000080371029b85595e9c40a6e155b965ce31b4e35dca538c6d38d77201831b4e35dc801ce6e155b96
noncomputable def c709trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2a538015b321ce31c15b8505760c7056e1415dc40a00015e6f5d73a155b313e55ce8556cc4f38c700000405c05ce8556cc4f3173a155b313c00188556cc4f
noncomputable def c709trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1984274893839) c709trrl c709trrr
noncomputable def c709tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1832441698) c709trl c709trr
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 256561309339277) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x15b86155b0056db85555b4c00050000c0000), (unpackWindows 35 3 6 0xc7251ce9502a540a79831c38c7000187255ce9572a55e55d75d75cc5d70175d831738c5c001731c41c94e3a538a94e29e3a55ce5d738c5ce0173801ce01832538c5ce31c40a94e21e3880001c0000), c709t⟩
theorem c709tlll_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tlll.values = true := by
  decide +kernel
theorem c709tllr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tllr.values = true := by
  decide +kernel
theorem c709tll_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127045132616961) c709tlll c709tllr (by decide +kernel) c709tlll_closed c709tllr_closed
theorem c709tlrl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tlrl.values = true := by
  decide +kernel
theorem c709tlrr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tlrr.values = true := by
  decide +kernel
theorem c709tlr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408521956220013) c709tlrl c709tlrr (by decide +kernel) c709tlrl_closed c709tlrr_closed
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 186153910461233) c709tll c709tlr (by decide +kernel) c709tll_closed c709tlr_closed
theorem c709trll_closed : every (GhostNGram.checkLocal c709M c709S 2) c709trll.values = true := by
  decide +kernel
theorem c709trlr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709trlr.values = true := by
  decide +kernel
theorem c709trl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 217529041082170) c709trll c709trlr (by decide +kernel) c709trll_closed c709trlr_closed
theorem c709trrl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709trrl.values = true := by
  decide +kernel
theorem c709trrr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709trrr.values = true := by
  decide +kernel
theorem c709trr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1984274893839) c709trrl c709trrr (by decide +kernel) c709trrl_closed c709trrr_closed
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1832441698) c709trl c709trr (by decide +kernel) c709trl_closed c709trr_closed
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 2) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 256561309339277) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 2945959217
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334c0d03370cd00c40f100c0c30f0c30f1
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffcb003003f3f203cb0f20fc8ff2
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 3029159217
noncomputable def c711tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe000d85400000032813b3a000185694ea2768b000000000600003a2768b0053a89da2c0ec50000281
noncomputable def c711tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeb3a00019b414e8113665a53a044d9941450113cd9eb1c0003684ece80089b1eb3a00226c69450113cd9
noncomputable def c711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82647581) c711tll c711tlr
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa7580021d3c14a2276547a52889d951c076000050fa758044edd99d60000403002889d951e9d6001beba052889e7aaa94a2279eaa01d80017aa814a4ed1a75a5293b469d40000065382002889e7aa80760113b76
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2767002229) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2276022600200018000), (unpackWindows 11 3 5 0x14a7414ef59d3b3b4a5014a0014a75803b00038000), c711t⟩
theorem c711tll_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tll.values = true := by
  decide +kernel
theorem c711tlr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tlr.values = true := by
  decide +kernel
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82647581) c711tll c711tlr (by decide +kernel) c711tll_closed c711tlr_closed
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 2) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2767002229) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 3061159217
noncomputable def c712tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x29a3800007484732100000c150001c0003305400004d94561d0162884d945a0730a000005010000000000c0000072136513054c2884d945a000000000c501
noncomputable def c712tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x5554d944c7d0162802136994a6a100000c7500055365131f4a6a1000213315553136517ca400164d945f291cc8400084cc5530a0084da65
noncomputable def c712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 5825277222697) c712tll c712tlr
noncomputable def c712trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1cc0084d98630a68001d84e9629a0007613a00001945f556805556517d5320000000c51c0801cc0001612a00055945f54c955556517d532
noncomputable def c712trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1629a00020e4f5553084d9291c001621364a4730a680008393c01cc00000a0f58a6802136618c84c000008036a1300000200c054c21364a47
noncomputable def c712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 213966689458566) c712trl c712trr
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 375299838856317) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x2136402134d94400080000c0000), (unpackWindows 15 3 6 0xa6a11cc85629a30a68001655554055500055554c0153001cc01629530a0001c0000), c712t⟩
theorem c712tll_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tll.values = true := by
  decide +kernel
theorem c712tlr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlr.values = true := by
  decide +kernel
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 5825277222697) c712tll c712tlr (by decide +kernel) c712tll_closed c712tlr_closed
theorem c712trl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trl.values = true := by
  decide +kernel
theorem c712trr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trr.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 213966689458566) c712trl c712trr (by decide +kernel) c712trl_closed c712trr_closed
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 2) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 375299838856317) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 3265959217
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30340cdc3340f100c0c3000c70f1
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffcb033003f3f203cb0f20fc8ff2
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 3349159217
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd0333700f1cc03430cdc00c73031000c03330cccc000f1
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c3cc0333003c030fc0fc8c3f233334c0f200fc8c0ce
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199885) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 2) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199885) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 3381159217
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3340fcd00334300dcc03430cd003c70031cc0c733f0000c033f0000c700f1
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfc0f3c000f303f8c0333003c03f2c0fcb00f233f3400f2303c8c3f2
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 2) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 3585959217
noncomputable def c716tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f130fc400f1c03c403f10c3c330f0000c000f0c03c30031
noncomputable def c716tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cdccf3703cd30f37c3cd0c33730cd00037000dcc03403cd
noncomputable def c716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c716tll c716tlr
noncomputable def c716trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff2f3fcbc3f203fcb0ff200fcb03f2fcf34c0f2f03c8c3f2
noncomputable def c716trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033c00cfc033cc0cf000ccc033cffc8fff2fffc8c00f
noncomputable def c716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c716trl c716trr
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c716t⟩
theorem c716tll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tll.values = true := by
  decide +kernel
theorem c716tlr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlr.values = true := by
  decide +kernel
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c716tll c716tlr (by decide +kernel) c716tll_closed c716tlr_closed
theorem c716trl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trl.values = true := by
  decide +kernel
theorem c716trr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trr.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c716trl c716trr (by decide +kernel) c716trl_closed c716trr_closed
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 2) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 3669159217
noncomputable def c717tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ec70000d25000e000d8540004ed1a1d3b3e0001857ece00002810000000ca07ecf8000615a53e99da2c014fa6768b0653e99da2c0ecfa6768b000000000600003a6768b0fb3e99da2c0ec50000281
noncomputable def c717tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x293b469f4eca4ed1a7d67d93b469f7ec700099e901d93b469f69f64ed1a7d653e04cd9969450133cd9053e04cd9941450133cd9fb3e00266c7ecf800964d651404cf36694f8133665
noncomputable def c717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1017773070769) c717tll c717tlr
noncomputable def c717trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa7d804cfee99f60005ff2a52899e7ea814a2679faa652899e7ea99f60133fba3b2899e7ea80760005faa002899e7eaa94a4ed1a7d05293b469f594a4ed1a7d00000194e0beca2679faa
noncomputable def c717trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa52899d951e9f6000974f052899d951ceca2676547fb2899d951d94a267654767d8000389d8ed000048301d8000143e9f60133b7e01d804cedf99f60133b7e67d8000120c00a2676547
noncomputable def c717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2883533692914) c717trl c717trr
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4314914167421) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2676026600240018000), (unpackWindows 17 3 5 0x529f653e0a7fecf9d9fa528ca5014a7d943b280053ec753ec67d803b00038000), c717t⟩
theorem c717tll_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tll.values = true := by
  decide +kernel
theorem c717tlr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tlr.values = true := by
  decide +kernel
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1017773070769) c717tll c717tlr (by decide +kernel) c717tll_closed c717tlr_closed
theorem c717trl_closed : every (GhostNGram.checkLocal c717M c717S 2) c717trl.values = true := by
  decide +kernel
theorem c717trr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717trr.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2883533692914) c717trl c717trr (by decide +kernel) c717trl_closed c717trr_closed
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 2) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4314914167421) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 3701159217
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1450133c5dfb3e00266c558f800964d561c0003494003800361500013bc6874ecf80099b13b3e0001857ece00002810000000ca0558fa6778b000000000600003a6778b03b140000a07ecf8000615
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28ac000974f002899dd51d58a267754701d8000143d9f60000483c3b4000120f1f60000e2701d804ceffa8ac0133fbac7d80017fc80000065382561c00267a68ac4ef1a7d01d80017eab1f60133bfe
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3385777667165) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2677026600240018000), (unpackWindows 13 3 5 0x2b1ffb3e767e8ac2b140028ac3b1f600ecc5140a280038000), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 2) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3385777667165) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 3845159237
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f033b0ce3fc83f2cfcbff2f3370f13334c3100c000c03c4032
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 3845159277
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f033b0ce3fc83f2cfcbff2f3370f13334c3100c000c03c4032
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 3845159337
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c337f0cdf03c430cdcc33400f1c03c4000c000c300300c0c4c0f1
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00ffcfc800cec033833f2ccfc8c3f200fcb03f2f0fc8f3f2
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 2) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 3845159377
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c0cec338ff20fcb3f2ffc80323337ccd03c40300030c31c3c7032
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 3845159437
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c40cdc334c3100c0c3000f00f1
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f033b0ce003cff200c83f2cfcbff2
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 3845159457
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f033b0ce3fc83f2cfcbff2f3370f13334c3100c003c03c4032
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 3845159477
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0f13337ccd30c7c3100c003cc0f00f1
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc338ccef33bff20fcb3f23fc80ce
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 3845159537
noncomputable def c726tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f3ff000f00fc0fc33f000c00f0c3c0ff0
noncomputable def c726tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334ff1ffc4ccdc3c43f1cff0c3103c73f1
noncomputable def c726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c726tll c726tlr
noncomputable def c726trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338ff2ffc800e00c83f2cf34fcdff373f2
noncomputable def c726trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3ffce0f3b3ce3f3b00f
noncomputable def c726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c726trl c726trr
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c726t⟩
theorem c726tll_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tll.values = true := by
  decide +kernel
theorem c726tlr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tlr.values = true := by
  decide +kernel
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c726tll c726tlr (by decide +kernel) c726tll_closed c726tlr_closed
theorem c726trl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726trl.values = true := by
  decide +kernel
theorem c726trr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726trr.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c726trl c726trr (by decide +kernel) c726trl_closed c726trr_closed
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 3845159557
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f033b0ce3fc83f2cfcbff2f3370f13334c3100c003c03c4032
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 3912359217
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03f0ce000fff2cfc8ff203380323337ccdc3c403030c40f100343f2
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 4552359217
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd03c70f100c0c3030c400d
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc338033003fff20fcb3f23fc80ce
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 3851559217
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f033b0ceffcb3f23fc800e00c8ccdf3340f100c0c31c3c43f2
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 3854759217
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fc33800fffcb3f23fc80ce00c8ccdf3340f100c0c31c3c43f2
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 3989159217
noncomputable def c732tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca058a380002819b100000a06ac4000028154d802c2ea00765df0ba8000000006000005df018001d802c2ea15365df0ba8
noncomputable def c732tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18a9be177b1000e585dec58a996177b1000ef85dec4003800361562a600018566ca8000615ab2a0001854003be03615
noncomputable def c732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65024641) c732tll c732tlr
noncomputable def c732trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b14001670800042ef81e54d80016a899560005aa200010194e08ec5000581e62a6f85d8f4ec5000038200000194e0a6c5000581e
noncomputable def c732trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15365df055f01d8000143c0765df050f54d802c157d53600004039b150bbe708ec542ef84e9b150bbe1399560000403
noncomputable def c732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015024646594) c732trl c732trr
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1694790415933) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3e172c2f77c005842ef000af80c0018000), (unpackWindows 10 3 5 0x2acacd9562a6cab153600ec9b1476280038000), c732t⟩
theorem c732tll_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tll.values = true := by
  decide +kernel
theorem c732tlr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tlr.values = true := by
  decide +kernel
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65024641) c732tll c732tlr (by decide +kernel) c732tll_closed c732tlr_closed
theorem c732trl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732trl.values = true := by
  decide +kernel
theorem c732trr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732trr.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015024646594) c732trl c732trr (by decide +kernel) c732trl_closed c732trr_closed
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1694790415933) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 4053159217
noncomputable def c733tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x628e0000a04000000328101d977c2ea15365df0ba8620e0000a0553600b0ba801d957c2ea153600b0aa0000000006000005df018001d802c2ea153655f0ba8
noncomputable def c733tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18a9961763d62a6f85d8f4003be177b162a6f85dec58a9961563d62a65855ec400396177b162a600018540038003615000ef80d8558a996177b1
noncomputable def c733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65024641) c733tll c733tlr
noncomputable def c733trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b150bbe70a6c542ef9c29b140016708ec542af9c29b150abe708ec5000581e9b14001607800040653823b140000e0800000653829b10001607800042ef81e
noncomputable def c733trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x153655f055f54d977c157c0765df050f54d802c155d53600b055f54d8000100c076000050f9b150abe138ec542ef84e9b150bbe13807655f050f
noncomputable def c733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015024384078) c733trl c733trr
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2663953466242) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7c2e585cb0addf0abe002c2177c2af000af80c0018000), (unpackWindows 8 3 5 0x62a6a9b00764d8a3b1536200038000), c733t⟩
theorem c733tll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tll.values = true := by
  decide +kernel
theorem c733tlr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlr.values = true := by
  decide +kernel
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65024641) c733tll c733tlr (by decide +kernel) c733tll_closed c733tlr_closed
theorem c733trl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trl.values = true := by
  decide +kernel
theorem c733trr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trr.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015024384078) c733trl c733trr (by decide +kernel) c733trl_closed c733trr_closed
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2663953466242) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 4117159217
noncomputable def c734tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e0328154d957c2aa18a380002810000000ca0553600b0aa80000000060000055f018001d802c2aa007655f0aa8
noncomputable def c734tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x62a6f8558f58a9be157b162a658558f58a996157b1000e000d854003be03615000e5855ec4003be157b1
noncomputable def c734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1694767253013) c734tll c734tlr
noncomputable def c734trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xec542af84e9b140016708ec542af9c29b150abe70a6c5000581e00000194e0800040653823b14001607800042af81e
noncomputable def c734trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x54d957c155c07655f050f54d802c155d53600004034210000100d88400004039b10000100c076000050f
noncomputable def c734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2664291825742) c734trl c734trr
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014954460034) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3e152c2b57c005842af000af80c0018000), (unpackWindows 10 3 5 0x18a9aa6c01d93628ec54d88621084200038000), c734t⟩
theorem c734tll_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tll.values = true := by
  decide +kernel
theorem c734tlr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tlr.values = true := by
  decide +kernel
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1694767253013) c734tll c734tlr (by decide +kernel) c734tll_closed c734tlr_closed
theorem c734trl_closed : every (GhostNGram.checkLocal c734M c734S 2) c734trl.values = true := by
  decide +kernel
theorem c734trr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734trr.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2664291825742) c734trl c734trr (by decide +kernel) c734trl_closed c734trr_closed
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 2) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014954460034) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
