import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c1042M : Machine 4 := unpackMachine4 8386383487
noncomputable def c1042tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf033c3cf0c3c0003c0000f3c3c
noncomputable def c1042tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f4c3dfff00310fc7c3d
noncomputable def c1042tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1042tll c1042tlr
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0fffccc0f333fcf3f0cccf30fc8ffdfff40f230ccff3
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1042t⟩
theorem c1042tll_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tll.values = true := by
  decide +kernel
theorem c1042tlr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tlr.values = true := by
  decide +kernel
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1042tll c1042tlr (by decide +kernel) c1042tll_closed c1042tlr_closed
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 8386399487
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303cf0f30ccf3d03c8f3300c7cc000f03000003c00fc00c3d
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 8475847487
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cf33303cfce0c38cce30cc032f3c7ff1f0c400000f0031fcc40f2
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 8479047487
noncomputable def c1045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f303c30f30cccce3f38f33ffc7f31f3c4031000003cf0c40f2
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1045t⟩
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  decide +kernel
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 8511047487
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0f3c3cc3333f8ffe3ccfff1fcc7cf100c40000c0003cf0c40f2
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 7810271587
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x52173826755374f7440000045382001148399340004e90ba1001001399359d501d3dd167540000a050ce800e9e4433ae9ba790000520e99c00000000400000004e99c0010e9d20c00000002281
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x218074e9dc0864dd3a776772074ddbd0ceba74543000f3a41d7d9dccdd376f67720001c5c00041d3403433a000142c0864e90eba433ae9ef2a80860002eba0000274d00c0038002717
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1154943573162) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1d3a4dd303a73a41d37520e009c00380010000), (unpackWindows 4 3 5 0x433a04300040000), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1154943573162) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 7810311587
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc34032ccc70f10034f3c00c403c000030030f3031
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff33fc0f3c3ff0f3c0c0c333c8ff2300cc0f
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 7810351587
noncomputable def c1049tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3303c3c0f3f03cfcc00003c0000003003cc00303c
noncomputable def c1049tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c4f33cfccf00031f0cf0333c3f0f3fc3c00cf3333c
noncomputable def c1049tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212028) c1049tlll c1049tllr
noncomputable def c1049tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0f40c3df30f43c3df33c4003df30c7c331f03c7c03d
noncomputable def c1049tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333320f0cb3c320ccc83032ff0f4033df0cf73032
noncomputable def c1049tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c1049tlrl c1049tlrr
noncomputable def c1049tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c1049tll c1049tlr
noncomputable def c1049trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c83cf2cf3c8fcf2cc3c8f0f2fccc800f20c3cbf0f2
noncomputable def c1049trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc33c30ff0c30330cf303fcfc8f0033f00c00c3
noncomputable def c1049trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1049trll c1049trlr
noncomputable def c1049trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033cf30ffcc3c00cf0f03cfc0f0c03cf00ffc03ffc0f
noncomputable def c1049trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccf0f33f3ccf3f33c0ccfcc33cf0cffc33fcccf
noncomputable def c1049trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12495) c1049trrl c1049trrr
noncomputable def c1049tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261315) c1049trl c1049trr
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 6 3 2 0xfcfcc3f00), c1049t⟩
theorem c1049tlll_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tlll.values = true := by
  decide +kernel
theorem c1049tllr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tllr.values = true := by
  decide +kernel
theorem c1049tll_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212028) c1049tlll c1049tllr (by decide +kernel) c1049tlll_closed c1049tllr_closed
theorem c1049tlrl_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tlrl.values = true := by
  decide +kernel
theorem c1049tlrr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tlrr.values = true := by
  decide +kernel
theorem c1049tlr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c1049tlrl c1049tlrr (by decide +kernel) c1049tlrl_closed c1049tlrr_closed
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c1049tll c1049tlr (by decide +kernel) c1049tll_closed c1049tlr_closed
theorem c1049trll_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049trll.values = true := by
  decide +kernel
theorem c1049trlr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049trlr.values = true := by
  decide +kernel
theorem c1049trl_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1049trll c1049trlr (by decide +kernel) c1049trll_closed c1049trlr_closed
theorem c1049trrl_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049trrl.values = true := by
  decide +kernel
theorem c1049trrr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049trrr.values = true := by
  decide +kernel
theorem c1049trr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12495) c1049trrl c1049trrr (by decide +kernel) c1049trrl_closed c1049trrr_closed
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261315) c1049trl c1049trr (by decide +kernel) c1049trl_closed c1049trr_closed
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 7810359587
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c8003d030f4c0f1330c4c331333c4c0310ccf000310c0f0000000c00003c0f0f00c31
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfccf3c33c0ccf3cc3c3c0f3f03c00cf0c03c33030030c30030f3c833f20f00cf00f
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 8235847587
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf0ffc3cc0f030ccc3f03ccf20cc80f230f00000c0003c00c433e
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 8450263587
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037031ccc70f130f0f3c000030000f0031
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf0ffc3c0cf03ccc0f03c8cf23fcbc0f
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 8517447587
noncomputable def c1053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc0e03380f300c4c31000300000f00f2
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  decide +kernel
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 8520647587
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb031ccc70f130f0f3c000030000f0031
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf0ffc3c0cf03ccc0f3fc8c0e3c3bc0f
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 9045471207
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc310f0c4ccc0000c4303100c00c30000000c00033000c0c0
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03c30030f00c3303003c800ce000340032030c80cce
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 9080671207
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf03f80f20fc8c030c343f10034031000300030c4032
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 9083871207
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f333c0fe03c83f2300c00d0c34031000300030c4032
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 9749479207
noncomputable def c1058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0cccc0f0f380f203380333fc4f3133c4031000030030c400d
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1058t⟩
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  decide +kernel
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 9781479207
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c333303c3fe03c80fe00ccff13cc4cf130c40000f000310cc400d
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 9045511207
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cf03303c0ce00c80f2300cf3100c4c31cc00000c000300c30000d
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 9048711207
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cf03303c0ce00c80f2300cf3130c4331c300000c00330000c400d
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 9055111207
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c310cc40c00003000cc030c0
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf03303cc0300c80f20338303
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 9077511207
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331cf0003130c70c00003000cc003c0
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf03303c0fe003403203c8c03
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 9080711207
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34c313cc43f1c3033c00003000cc00031
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf03f8c0300c80f20fc8f03
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 9083911207
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d30c4f3100370c00003000cc00031
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0f3c3cc0303c83f203f8f03
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 9093511207
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33c800e300cc0d00cb031000003100340f2
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 9109511207
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33c800e300cc0d00cb031000003100340f2
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 9141511207
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d00cb0f10034c0dc0c433100000c000c7331
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc0f3c3ff0f300cf0333c8ff200f8c0f
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 9669511207
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20038c330034c0d0003c0000c4032
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 9685511207
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20038c330034c0d0003c0000c4032
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 9688711207
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20038c330034c0d0003c0000c4032
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 9695111207
noncomputable def c1072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0f03c800e00cc00d3037c000000c0000c4032
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1072t⟩
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  decide +kernel
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 9717511207
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340310cc40c00003c00fc03cc0
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf33303c03e3c3403203c8c33
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 9720711207
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03c400d3037cc00003c00fc00031
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf3cccc0f3c3c03e00c80f20fc8c33
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 9723911207
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f200f8c330034c0d0003c0000c4032
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 9048751207
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf430320ccf7f03d00cf4f33d0c0f7f031000f4003100003c0003c0c4f03d
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03ff003fc338f0030c03ff0f20c33830f2fc0c800f23c3c8f0ce
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 9055151207
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc313ccc400313c0c40c31f0c03c0c000003c000f3003ccc0
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f00c3cfc033cc0c300f0c3383cce0c0c83c32003c8f003
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 9080751207
noncomputable def c1078tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f43f100f4c31000300000c7c31
noncomputable def c1078tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbffd30c83fd0cf4f3dfcf4ffd
noncomputable def c1078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1078tll c1078tlr
noncomputable def c1078trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f80fe33f8ff233cbcf20fcbff2
noncomputable def c1078trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0ffffbc03303cccf
noncomputable def c1078tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1078trl c1078trr
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1078t⟩
theorem c1078tll_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tll.values = true := by
  decide +kernel
theorem c1078tlr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tlr.values = true := by
  decide +kernel
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1078tll c1078tlr (by decide +kernel) c1078tll_closed c1078tlr_closed
theorem c1078trl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078trl.values = true := by
  decide +kernel
theorem c1078trr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078trr.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1078trl c1078trr (by decide +kernel) c1078trl_closed c1078trr_closed
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 9083951207
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c80f233c8c323cf7f3df0cbc3d00f4c3d30c4000c000031f0c433d
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fc03303cccf3ffbcfe0ff80fe3fcbff233fbffe
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 9346351287
noncomputable def c1080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00fc0300c403d0000c003030c32
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1080t⟩
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  decide +kernel
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 9346351327
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30c80f2f00c031000000c303003d
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 9346351347
noncomputable def c1082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f2f00c03d0000c0c00c4c32
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1082t⟩
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  decide +kernel
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 9346351387
noncomputable def c1083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cbc03003c03d0000c0c00c4c32
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1083t⟩
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  decide +kernel
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 9346351527
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310cc4f3c00003c030f00fc
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3ffc3303ff033cc80f2f00fcc3
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 9346351587
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303cf0ffc0c0f2f00fcc330c833100f4f3c0000c3c00c4f32
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 9538351207
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cbc0300f400000c4c32
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 9986351227
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dc0c403dc0f7ccc000300c3330031
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3cbc33303f0f230cbc3203c8cf2
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 9986351327
noncomputable def c1088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fffccc0ffccc0f2f0cfcf330c803100f4ccc000030c3f30f32
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1088t⟩
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  decide +kernel
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 9986351347
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf40310000cccf33003d
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303ccf230cbc3203cbcf2
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 9986351387
noncomputable def c1090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f303c30ff3cfc33fccfff33cc803d30c8fcc0000ccc00c40f2
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1090t⟩
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  decide +kernel
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 9986351527
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310cc43fc00003c033f0ffc
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3fff3303ff333cc80f2f0cfcf3
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 9986351587
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0f3c3fcf3f0cff33ffccf3200f4c3200c400033f0ffc0cc40f2
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 10178351207
noncomputable def c1093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320cf4f3dfcf4c3d000003100f7c3d
noncomputable def c1093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fc3303c8cf2f3c8c0f
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1093t⟩
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  decide +kernel
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 9045559207
noncomputable def c1094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f3c0cc0f033803d03c8c0330c70c000c43000003000cc00f31
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1094t⟩
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  decide +kernel
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 9048759207
noncomputable def c1095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f3c0cc0f033803d03c8c030cc403130c73000003000c300f31
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1095t⟩
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  decide +kernel
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 9055159207
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc403130c40c00003000cc030c0
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf03303cc0300f40f20338303
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 9077559207
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c73c000c70c00003000cc003c0
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf03303c0fe3cc403d03c8c03
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 9666399247
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7331c3c403d00c70310000c0c3c30331
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf0ffc3c0cf03ccc0f03c8cf23fcbc0f
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 9666399287
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f40031000f4f00c0000330000c033f00c
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cf0f3fc3cc00f3003c8c033f00cc30f3
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 9666399427
noncomputable def c1100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc0f3c3c0f230f4f3d03cc3313cf0031f300000f003f0030f003d
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1100t⟩
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  decide +kernel
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 9666399467
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3df0f433d00f40310cc4c3d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3cc0ff03ff0f03cfc33fccc0f2f0cbf32f3cbcf3
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 9666399487
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f4331fcf003100f4c3cf0f3f000003c00f300f3c
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf303cf0f033ff3303cc0f23cf7f3df0cfcf3
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 9829599207
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc0f3c3cf3e03c8c3e03ccc3d0cc403df300000f003f0000c4f3d
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 10955983207
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf0c383f20038c3300c8c3d03f40310003c000fc40f2
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 10959175207
noncomputable def c1105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0cccc0f003833d03c80330cc4cc000c4f000000c00030003d
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1105t⟩
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  decide +kernel
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 10331847247
noncomputable def c1106tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f31c0c4c31f0c700ccc333000003000c300031
noncomputable def c1106tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf23ccbf3203cbc320ccb03203c403230cb332
noncomputable def c1106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1106tll c1106tlr
noncomputable def c1106trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33b0cecc38f0efc38c0ef03800e0fcb3f2c03830e
noncomputable def c1106trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3cccf303fc0f3c3ff03330fc03f338c033c0fcc3
noncomputable def c1106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1106trl c1106trr
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1106t⟩
theorem c1106tll_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tll.values = true := by
  decide +kernel
theorem c1106tlr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tlr.values = true := by
  decide +kernel
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1106tll c1106tlr (by decide +kernel) c1106tll_closed c1106tlr_closed
theorem c1106trl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106trl.values = true := by
  decide +kernel
theorem c1106trr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106trr.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1106trl c1106trr (by decide +kernel) c1106trl_closed c1106trr_closed
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 10331847447
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33323cccb3031000c80332f00f0003100000c000300f03031
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c30c33c30ff0c33033bc0ce003c8000e003383003
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 10971903207
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20038c330034c0d0003c0000c4032
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 10971943207
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f7c31fcc7cf1f303fc00003c00fc00031
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3cc333cccc0f0c38cce00c80f20038fce
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 10971983207
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f130f4f3df303fc00003c00fc00031
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf0c38c3303c83f20038f33
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 11035847207
noncomputable def c1111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cf33303cfce0c38cce30cc0f2ffc4032fcc400000c7c31f3c400e
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1111t⟩
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  decide +kernel
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 11045599207
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d33000310000c003c0003d
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0f3c3c0cf0cf80f30cc80f200f8cf3
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 11109599207
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3df0f403d30f433df303f003303c000000c003c00031
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3c3ccf3303c0cffcf833e3cf8c3e03c803ef0f80f3
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 11304679207
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d3c343313cc4c0d3f000310000cc00f00c31
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c3f3cfccc0fcccc0f300f80fec0cf0f3
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 10667847327
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c803ef00c031000000c3030c32
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 10667847387
noncomputable def c1116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303cc0300f8003f00c03230c8c0c000000c00c40f2
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1116t⟩
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  decide +kernel
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 10667847527
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80310cc4f3c00003c030f00fc
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3ffc3303ff0303c803ef00fcc3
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
noncomputable def c1118M : Machine 4 := unpackMachine4 10667847587
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3200c4c320cc833c000030030f0f3c
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30cc0f3c3c0c300fbc03fc0ccc3
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 10987983207
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cbc3203cbffd0ff4ffd30c8cfdf0f40fd0fc4000f00003130f7cfd
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ff0ccc0f333cf3ef0f833e00f83f23fcbff230fbf3e
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 10987999207
noncomputable def c1120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf8303e3c3c800f20c3cbf0f23c0cbf03d0c0c8003100003f0003c0f7f032
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33ff00f0c03cf00f0c33ff33e3c0cc333efc0f8033e3ccfbf033
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1120t⟩
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tl.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 11307847327
noncomputable def c1121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fffccc0ffccc03ef0cfcf33cc803130c8ccc000030c3f300f2
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1121t⟩
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  decide +kernel
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 11307847387
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3203c833100c8c323330fcc00000c00330031
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3fff3303c30f3ccff3330cfc330ccfcf3
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 11307847527
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80310cc43fc00003c033f0ffc
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3fff3303ff3303c803ef0cfcf3
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 11307847587
noncomputable def c1124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3203c833130c83320ff0ffc00003c033f0031
noncomputable def c1124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fff3303cf0ff3cc3f3f0cff3333ccff3
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1124t⟩
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tl.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tr.values = true := by
  decide +kernel
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 11007047227
noncomputable def c1125tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3003c0cf0330000030000c000c0
noncomputable def c1125tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc333f0c033330c3033c0c0c30f0c
noncomputable def c1125tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c1125tlll c1125tllr
noncomputable def c1125tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c4fccf3303cccf33fcc
noncomputable def c1125tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccbf310cc73313cc4332
noncomputable def c1125tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1125tlrl c1125tlrr
noncomputable def c1125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1125tll c1125tlr
noncomputable def c1125trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f803ec3c8cf2f3cb03e
noncomputable def c1125trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfcfe03cf0fe3cfbf3e03f8cfe
noncomputable def c1125trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1125trll c1125trlr
noncomputable def c1125trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cc0ff03cff3f3cc3f3cfcfff3
noncomputable def c1125trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1125trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16143) c1125trrl c1125trrr
noncomputable def c1125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1125trl c1125trr
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1125t⟩
theorem c1125tlll_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tlll.values = true := by
  decide +kernel
theorem c1125tllr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tllr.values = true := by
  decide +kernel
theorem c1125tll_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c1125tlll c1125tllr (by decide +kernel) c1125tlll_closed c1125tllr_closed
theorem c1125tlrl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tlrl.values = true := by
  decide +kernel
theorem c1125tlrr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tlrr.values = true := by
  decide +kernel
theorem c1125tlr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1125tlrl c1125tlrr (by decide +kernel) c1125tlrl_closed c1125tlrr_closed
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1125tll c1125tlr (by decide +kernel) c1125tll_closed c1125tlr_closed
theorem c1125trll_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125trll.values = true := by
  decide +kernel
theorem c1125trlr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125trlr.values = true := by
  decide +kernel
theorem c1125trl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1125trll c1125trlr (by decide +kernel) c1125trll_closed c1125trlr_closed
theorem c1125trrl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125trrl.values = true := by
  decide +kernel
theorem c1125trrr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125trrr.values = true := by
  decide +kernel
theorem c1125trr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16143) c1125trrl c1125trrr (by decide +kernel) c1125trrl_closed c1125trrr_closed
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1125trl c1125trr (by decide +kernel) c1125trl_closed c1125trr_closed
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 11007047247
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2f3c8ff203cb0f10cc8cf2c0c7f0c00c7c0c0000c0c3c33331
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3fc0f3c3c0cf33cff3e03cc33e30fbc3e3cf8c0f
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 11007047587
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cf0f033ccf30cf80f3303c0f200c43323cf000030f3c3cfcf003e
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 12229511207
noncomputable def c1128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c03303c800e30cc00d3037c000000c0000c4032
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1128t⟩
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  decide +kernel
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 12245511207
noncomputable def c1129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c03303c800e30cc00d3037c000000c0000c4032
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1129t⟩
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  decide +kernel
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 12248711207
noncomputable def c1130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c03303c800e30cc00d3037c000000c0000c4032
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1130t⟩
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  decide +kernel
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 12277511207
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37cc000c43313c03f000000c00f0000c0
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3cf33003cc0f00f80333c3403203c8c33
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 12280711207
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c3403103c400d3c03f000000c00f003cc0
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0f333c00f303c30f00ccc3303c83f200f8f33
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 12283911207
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c03303c803e30cc00d3037c000000c0000c4032
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 12226399267
noncomputable def c1134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c1134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2fcf7032ccc833dccf4c3d00f703df0f4f3d
noncomputable def c1134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1134tll c1134tlr
noncomputable def c1134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cccf33ccff3303cfc330ccf033f3c803330cf333
noncomputable def c1134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffc3c0cfc33c30fcc3cc0f003f00ff03cf0f
noncomputable def c1134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1134trl c1134trr
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1134t⟩
theorem c1134tll_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tll.values = true := by
  decide +kernel
theorem c1134tlr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tlr.values = true := by
  decide +kernel
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1134tll c1134tlr (by decide +kernel) c1134tll_closed c1134tlr_closed
theorem c1134trl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134trl.values = true := by
  decide +kernel
theorem c1134trr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134trr.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1134trl c1134trr (by decide +kernel) c1134trl_closed c1134trr_closed
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 12226399467
noncomputable def c1135tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3303cc030f0f000000c00f003f00
noncomputable def c1135tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3dfcf003100f7c3d
noncomputable def c1135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1135tll c1135tlr
noncomputable def c1135trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30ccff3303cc033fcc80f2f3cbc33
noncomputable def c1135trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c1135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1135trl c1135trr
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1135t⟩
theorem c1135tll_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tll.values = true := by
  decide +kernel
theorem c1135tlr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tlr.values = true := by
  decide +kernel
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1135tll c1135tlr (by decide +kernel) c1135tll_closed c1135tlr_closed
theorem c1135trl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135trl.values = true := by
  decide +kernel
theorem c1135trr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135trr.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1135trl c1135trr (by decide +kernel) c1135trl_closed c1135trr_closed
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 12315855207
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc800f23ffc4f00d030c8f0313c3c4003100003c0000c0c4f3f1
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c03c33330fccc30f30cf383fce03c3800ce0c3380033
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 12315935207
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c03303c80ce33ccc3df0f40310003c0030c4332
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 14101455207
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf303f00c3003000003000f003300
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0ce30fcf0d30c4f3130340f2
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 14104655207
noncomputable def c1139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc70c0f3033000003000f003f00
noncomputable def c1139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0ce30fcf0d0cc4f3130340f2
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1139t⟩
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tl.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tr.values = true := by
  decide +kernel
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 14299855207
noncomputable def c1140tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c4f3100c703130c7f00c303c000003000cc03cc0
noncomputable def c1140tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32f0c8332ccc8032c0c8f0d3037c0dfc34c32
noncomputable def c1140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1140tll c1140tlr
noncomputable def c1140trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc380ce0c3b30e3c3b00e303bcf2c3c8cf2003bc0e
noncomputable def c1140trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff30cc3ff0fcf03fc0cc03333bccef00ccc3
noncomputable def c1140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1140trl c1140trr
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1140t⟩
theorem c1140tll_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tll.values = true := by
  decide +kernel
theorem c1140tlr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tlr.values = true := by
  decide +kernel
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1140tll c1140tlr (by decide +kernel) c1140tll_closed c1140tlr_closed
theorem c1140trl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trl.values = true := by
  decide +kernel
theorem c1140trr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trr.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1140trl c1140trr (by decide +kernel) c1140trl_closed c1140trr_closed
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 14363855207
noncomputable def c1141tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cc00f00fc03c0000030003000300
noncomputable def c1141tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc7c310cc70313303cc000c4c31
noncomputable def c1141tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12480) c1141tlll c1141tllr
noncomputable def c1141tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3430dcc34c0dfcc400dc037c0d
noncomputable def c1141tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccbc3200cb03230c8332
noncomputable def c1141tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1141tlrl c1141tlrr
noncomputable def c1141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1141tll c1141tlr
noncomputable def c1141trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef03800ec3c8cf2f3cb00e
noncomputable def c1141trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcce000f0ce3c3bf0e0338cce
noncomputable def c1141trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1141trll c1141trlr
noncomputable def c1141trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30cf03f00c303cc0ff03
noncomputable def c1141trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3f00ff03f30fc33f
noncomputable def c1141trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1141trrl c1141trrr
noncomputable def c1141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1141trl c1141trr
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1141t⟩
theorem c1141tlll_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tlll.values = true := by
  decide +kernel
theorem c1141tllr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tllr.values = true := by
  decide +kernel
theorem c1141tll_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12480) c1141tlll c1141tllr (by decide +kernel) c1141tlll_closed c1141tllr_closed
theorem c1141tlrl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tlrl.values = true := by
  decide +kernel
theorem c1141tlrr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tlrr.values = true := by
  decide +kernel
theorem c1141tlr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1141tlrl c1141tlrr (by decide +kernel) c1141tlrl_closed c1141tlrr_closed
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1141tll c1141tlr (by decide +kernel) c1141tll_closed c1141tlr_closed
theorem c1141trll_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trll.values = true := by
  decide +kernel
theorem c1141trlr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trlr.values = true := by
  decide +kernel
theorem c1141trl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1141trll c1141trlr (by decide +kernel) c1141trll_closed c1141trlr_closed
theorem c1141trrl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trrl.values = true := by
  decide +kernel
theorem c1141trrr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trrr.values = true := by
  decide +kernel
theorem c1141trr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1141trrl c1141trrr (by decide +kernel) c1141trrl_closed c1141trrr_closed
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1141trl c1141trr (by decide +kernel) c1141trl_closed c1141trr_closed
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 14555855207
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c70c0f300031cc03f000003000f0000c0
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc0ce330cc3f3c343323cc4c0d0c340f2
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 14683855207
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c70c03303cc0cc03f000003000f0000c0
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc0ce330cc3f3c343323cc4c0d0c340f2
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 14875855207
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc034f00d3c3c4f3f13ffc400310c0c7c00000000c0003c000f031
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc303f0ff3833330fccc00ce0c338030e00cc800f203c3833ce
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 14939855207
noncomputable def c1145tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7cc000c4c31cc03f000003000f0030c0
noncomputable def c1145tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3200cbc320cc8f0dfcc4c0df037f0d
noncomputable def c1145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1145tll c1145tlr
noncomputable def c1145trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33bf0e0338ccef03830ef3c800e3038f0e
noncomputable def c1145trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cfccf3f0ccf33fccfcf3
noncomputable def c1145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1145trl c1145trr
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1145t⟩
theorem c1145tll_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tll.values = true := by
  decide +kernel
theorem c1145tlr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tlr.values = true := by
  decide +kernel
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1145tll c1145tlr (by decide +kernel) c1145tll_closed c1145tlr_closed
theorem c1145trl_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145trl.values = true := by
  decide +kernel
theorem c1145trr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145trr.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1145trl c1145trr (by decide +kernel) c1145trl_closed c1145trr_closed
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 15003855207
noncomputable def c1146tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31c303cc000c73000003000f003f00
noncomputable def c1146tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2fc340320ccbc0d3cc7f313034f0d
noncomputable def c1146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1146tll c1146tlr
noncomputable def c1146trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330338ccef338f0e303bc0e0c3bf0e
noncomputable def c1146trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffcf33ccff3333ccc3f
noncomputable def c1146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1146trl c1146trr
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1146t⟩
theorem c1146tll_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tll.values = true := by
  decide +kernel
theorem c1146tlr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tlr.values = true := by
  decide +kernel
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1146tll c1146tlr (by decide +kernel) c1146tll_closed c1146tlr_closed
theorem c1146trl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146trl.values = true := by
  decide +kernel
theorem c1146trr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146trr.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1146trl c1146trr (by decide +kernel) c1146trl_closed c1146trr_closed
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 14175055207
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3103030c0f3033000003000f003f00
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f033830330fcf0d0cc4f3130340f2
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 14303055207
noncomputable def c1148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f2033830300c4c310003000f000c0d
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1148t⟩
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  decide +kernel
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 14367055207
noncomputable def c1149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f0c0c0f203380c3003403130c4c000003000f000c0d
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  decide +kernel
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 14495055207
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc70c0f3033000003000f003f00
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc30330fc0f23cc4c0d3c340ce
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 14559055207
noncomputable def c1151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc70c0f3033000003000f003f00
noncomputable def c1151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc30330fc0f23cc4c0d3c340ce
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1151t⟩
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tl.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tr.values = true := by
  decide +kernel
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 14623055207
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf313037cc000c4c31cc03f000003000f0030c0
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc3033c0cc3f033800300c80f20038c03
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 14687055207
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31c303cc000c73000003000f003f00
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc30330fc0ce3034f0d03c8003
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 14815055207
noncomputable def c1154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc70c03303cc0cc03f000003000f0000c0
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc0ce0cccc3f0c34f0d0cc4f3130340f2
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1154t⟩
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 14879055207
noncomputable def c1155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33330fc0ce30340f20f38c3133c7c00000300000c4ff1
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1155t⟩
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  decide +kernel
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 14943055207
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f310cc4f3130c7cc000c7c31c303f000303c000003000cc00cc0
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30ffcce0ccfc3f03380f233c8f0df03430dfc34cce
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 15007055207
noncomputable def c1157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f310cc4f3130c7cc000c7c31c303f000303c000003000cc00cc0
noncomputable def c1157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30fc33333cfc3f33380f20338f0df03430dfc37cce
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1157t⟩
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tl.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tr.values = true := by
  decide +kernel
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 15135055207
noncomputable def c1158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3103030c0f3033000003000f003f00
noncomputable def c1158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f033833330fcf0d0cc4f3130340f2
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1158t⟩
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tl.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tr.values = true := by
  decide +kernel
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 15263055207
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc70c0f3033000003000f003f00
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33330fc0f23cc4c0d3c340ce
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 15327055207
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc0cf03fc0cc03f000003000f0030c0
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc0f30fccc3f03c80ce3cc4c0d3c34333
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 14133455207
noncomputable def c1161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03cc00f033c0cc03f000003000f0030c0
noncomputable def c1161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03c80fe30fcc0d30c43313cc4f0d
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1161t⟩
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tl.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tr.values = true := by
  decide +kernel
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 14136655267
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f1000c430313c3c4f0cc00000c0003c00003cc
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc33fe0c0ffc03e03f3400f203fc800fe
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
