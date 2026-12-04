import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part077
noncomputable def c439M : Machine 4 := unpackMachine4 2078759207
noncomputable def c439tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5cdbb458b61728eb962d9dca3ae400380026158b160000a04000000228162d8000bae58ba5bb9b6862e802e6da000a5bb9b685b1d6ee516000000001005b1c00004016c700b9458002802e6da0ec58000281
noncomputable def c439tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe5cd99d58b8972867562e3dca19d5719e6ddce95c6600173a4079e6ddce962e200099d62c5e6dd6658b160015994ec5e6dd6658b17dcdbb462c59736ed10001dcdbb44ec5f736ed13b1600159940798005ce9
noncomputable def c439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015113019089) c439tll c439tlr
noncomputable def c439trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5c58000162d8b8dbb9d4e01d8000162d8b880b9d4e8b1794762c800380b9d4e000f6ee753a2c5805d8b25c599b774b8ec5805d8b25c5800174b8000004538200019b74e080760005d2e01d99b774b8ec5e51d8b2
noncomputable def c439trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x62d9dcd9ddc0765bb95db62d85cd9dde2c5f73aa478b165cea91cec5f73aa4701d802e576d8b8dbba9b362e202ea6cc003dbba9b35c596ee568c000173aa1f0001dcea87d71600b95a3000e02ea6ccec5973aa47
noncomputable def c439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1698122696471) c439trl c439trr
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1064527477) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x336edbb90173dcd8b9b77282e5000140010000), (unpackWindows 8 3 5 0x62e2b8b18b600ec8b16762c0038000), c439t⟩
theorem c439tll_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tll.values = true := by
  decide +kernel
theorem c439tlr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tlr.values = true := by
  decide +kernel
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015113019089) c439tll c439tlr (by decide +kernel) c439tll_closed c439tlr_closed
theorem c439trl_closed : every (GhostNGram.checkLocal c439M c439S 2) c439trl.values = true := by
  decide +kernel
theorem c439trr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439trr.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1698122696471) c439trl c439trr (by decide +kernel) c439trl_closed c439trr_closed
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 2) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1064527477) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 8478759207
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff10c034f3f13f3c733f1cffc73c31cfcc40031000000c00cc0c4f0f1
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f330cc333333ccccfce0ff38ccce003c8c0ce0cf38c033
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 2) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 21278759207
noncomputable def c441tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0xb88b88565e8507030b89b7a140f40c222e26de8503d0301cc2e21597a141c0c2e26c00003d0300000000000000800000000565e5c2000000004d9797080222e26c00003d030
noncomputable def c441tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x2e270b00000088f400001c000008c1500000765e5c230540000000000085012e22e24d97a141c1c2e22400000050100730b0000001404000001979708501
noncomputable def c441tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 518116900357034096) c441tlll c441tllr
noncomputable def c441tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x2e22e20003d071b622e26de8504cc651cc2e20003d071b622e26c000014c6500730b00565e897401cc2d04d97a25d30b89b0000053194c2e26de8504cc65
noncomputable def c441tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x730b65e8504e25c2e22c01597a28570b88b41365e8a14000755e8504d9792e22e28503d071b400075400001597989c2d500000565e6270b55e8504d979
noncomputable def c441tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 518116959866592365) c441tlrl c441tlrr
noncomputable def c441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 831409845538398781) c441tll c441tlr
noncomputable def c441trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x1e141365e5689c2e27a141378b800001c000565e562e270b0001597958000730000015e2e0000000000851c08000001e5c21470289c2e20000057898000731e8504de2e
noncomputable def c441trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x30b89c00565e84bc00000001597971f00000041365e5c7c000731365e5cb0b89c2e2000000240c000730000000b0b0001cc1597972c2cb89b30000000f17
noncomputable def c441trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 831409878944079446) c441trll c441trlr
noncomputable def c441trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x88b89c7a140f2d0e22e27000003cb4330b89c7a140f2d0c00001e14137953330b89c41365e84be22e27104d97a12f00000700015e54ccc2e27000003cb43
noncomputable def c441trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x2e270b8504de562cb88b8a141365b7b2e270b00015e562cb88b88000565b7b89c2e24d97a12d0cb89b3197a140f4f1cc2e20001596dec730b8a141365b7b
noncomputable def c441trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2481686277761026883) c441trrl c441trrr
noncomputable def c441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2462948927533981999) c441trl c441trr
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2030598799442056073) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 4 6 0x4d97a11597a141365e00565e8504d90001594d97971597977a141365e8507a140f00000f00000565e5c2000002000000), (unpackWindows 13 4 6 0x2e22e289c2e21cc2e288b89c30b89c88b89b30b89b0001cc70b88b2e270b00730b000007000000), c441t⟩
theorem c441tlll_closed : every (GhostNGram.checkLocal c441M c441S 3) c441tlll.values = true := by
  decide +kernel
theorem c441tllr_closed : every (GhostNGram.checkLocal c441M c441S 3) c441tllr.values = true := by
  decide +kernel
theorem c441tll_closed : every (GhostNGram.checkLocal c441M c441S 3) c441tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 518116900357034096) c441tlll c441tllr (by decide +kernel) c441tlll_closed c441tllr_closed
theorem c441tlrl_closed : every (GhostNGram.checkLocal c441M c441S 3) c441tlrl.values = true := by
  decide +kernel
theorem c441tlrr_closed : every (GhostNGram.checkLocal c441M c441S 3) c441tlrr.values = true := by
  decide +kernel
theorem c441tlr_closed : every (GhostNGram.checkLocal c441M c441S 3) c441tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 518116959866592365) c441tlrl c441tlrr (by decide +kernel) c441tlrl_closed c441tlrr_closed
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 3) c441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 831409845538398781) c441tll c441tlr (by decide +kernel) c441tll_closed c441tlr_closed
theorem c441trll_closed : every (GhostNGram.checkLocal c441M c441S 3) c441trll.values = true := by
  decide +kernel
theorem c441trlr_closed : every (GhostNGram.checkLocal c441M c441S 3) c441trlr.values = true := by
  decide +kernel
theorem c441trl_closed : every (GhostNGram.checkLocal c441M c441S 3) c441trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 831409878944079446) c441trll c441trlr (by decide +kernel) c441trll_closed c441trlr_closed
theorem c441trrl_closed : every (GhostNGram.checkLocal c441M c441S 3) c441trrl.values = true := by
  decide +kernel
theorem c441trrr_closed : every (GhostNGram.checkLocal c441M c441S 3) c441trrr.values = true := by
  decide +kernel
theorem c441trr_closed : every (GhostNGram.checkLocal c441M c441S 3) c441trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2481686277761026883) c441trrl c441trrr (by decide +kernel) c441trrl_closed c441trrr_closed
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 3) c441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2462948927533981999) c441trl c441trr (by decide +kernel) c441trl_closed c441trr_closed
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 3) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2030598799442056073) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 2101159207
noncomputable def c442tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c40031c00c4c031ccf00f3c00000300000cf03f3c0
noncomputable def c442tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc34cf0df3c343f0dfc0340f0d0c037300d3c0370f0d
noncomputable def c442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c442tll c442tlr
noncomputable def c442trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cbc0f20c3cb30f2003cb00f2ffc3430cdcc334c0f2
noncomputable def c442trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00fc0fccc3f3f0fcfc033303fbc0fe300cc03f3
noncomputable def c442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c442trl c442trr
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c442t⟩
theorem c442tll_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tll.values = true := by
  decide +kernel
theorem c442tlr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tlr.values = true := by
  decide +kernel
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c442tll c442tlr (by decide +kernel) c442tll_closed c442tlr_closed
theorem c442trl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442trl.values = true := by
  decide +kernel
theorem c442trr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442trr.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c442trl c442trr (by decide +kernel) c442trl_closed c442trr_closed
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 3381159207
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c34300dcc0340f0d000c700310000033c0ccf033031
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f300cc03f3c0fccc0f20c33400f2c03c8c0fe
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 4661159207
noncomputable def c444tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8a040004f70281c38e0000a068bc7277e380001c9ee140ec580002817271c9df8e18bc00b7e38a2f002df8e0003f27b8300000000040000380bb830727002df8e18bc7277e38
noncomputable def c444tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1458005c6d3b177e4f1b4ec5cefc9e105165bf27870e4cefc9e105173bf27870e4df93c5dc3925bf27840004f70a1d000f3dc18540001770a1dc3920017174ec596fc9e1
noncomputable def c444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533845) c444tll c444tlr
noncomputable def c444trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x138700b74f25e1c02dd3c80765f93dae5e1d7e4ee980760005dae00297e4f6b93870005b9e5e1c0016e7800000453824e1c0000e0978700003820001b814e093875f93ba6
noncomputable def c444trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18bc4efc74fa2f13bf1d3e8bc16fc74f72705bf1d3d8bc16fc74f72713bf1d3c00a00bb5c301d9c9ed70dc9c00007175e1dc9dd3c8076000058ba2f00001c5c00a727b5c3
noncomputable def c444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1342028870898) c444trl c444trr
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87475960941) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x13bf0b7e727b0177c9dc05bdf939ee000140010000), (unpackWindows 12 3 5 0xa2f0c5e1c9c00145e1c9c38076028b3b1787240038000), c444t⟩
theorem c444tll_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tll.values = true := by
  decide +kernel
theorem c444tlr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tlr.values = true := by
  decide +kernel
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533845) c444tll c444tlr (by decide +kernel) c444tll_closed c444tlr_closed
theorem c444trl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444trl.values = true := by
  decide +kernel
theorem c444trr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444trr.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1342028870898) c444trl c444trr (by decide +kernel) c444trl_closed c444trr_closed
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 2) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87475960941) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 5941159207
noncomputable def c445tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb3920000a04ec5800028172eda9e74e28bb6a79d380001a9e6141cbb00b9d38a2ec02e74e0003ea798300000000040000380b983062ec02e74e18bb6a79d38
noncomputable def c445tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5173cea766ce58005b6505165cea764ec5cf3a9d9b3973cea7640004f30a1d3b165cea764003cf3061500013cc0a04003800261500005cc2876ce5973a9d9
noncomputable def c445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c445tll c445tlr
noncomputable def c445trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5d9c000120c076000058b01d99d4f2b97676753cae00299d4f2b800066053825d9c0017298145e753b653b179d4ed96ce5e753b6500000114e080760005cae
noncomputable def c445trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5d9c02e57ad7676a795eb62ed3ce9d3dcbb4f3a74fa2ed3ce9d3d8bb173a74f72ec5ce9d3c0766a795c3a2ec0001c5c00a00b95c30029a9e570e8bb173a74f
noncomputable def c445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974342780695) c445trl c445trr
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87375764325) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4f3a2e75a9e405ce7539e6000140010000), (unpackWindows 11 3 5 0x145d9cbb31760028bb38076028bb396762c0038000), c445t⟩
theorem c445tll_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tll.values = true := by
  decide +kernel
theorem c445tlr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tlr.values = true := by
  decide +kernel
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c445tll c445tlr (by decide +kernel) c445tll_closed c445tlr_closed
theorem c445trl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445trl.values = true := by
  decide +kernel
theorem c445trr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445trr.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974342780695) c445trl c445trr (by decide +kernel) c445trl_closed c445trr_closed
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87375764325) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 8501159207
noncomputable def c446tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a0400046a228100240eedd800753bbb7603a920000a04124800c7583a93b731d6000380bb728000000004000003a351003a920031d6007503bb760
noncomputable def c446tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3f76e5450001ddba3255848000eb196120003ac5584f76eeb10024063b094075398ec25000f1a89454000176e91d01d4063b094003f76e8a9
noncomputable def c446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533589) c446tll c446tlr
noncomputable def c446trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12c001dda63ab1b7776980006dd1a9e01d40017698eac001dda600000114e08000544538204920016db4ea4801db6d3a93b776db40006dd1382
noncomputable def c446trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x149b0000677526dddb99dc07503bb4bb01d4eeed2ed49b776e64704b000312eceac6dcc4bb01d4e8d522e49b00006173ab000312ec00900bb4bb
noncomputable def c446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31406949515) c446trl c446trr
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1006345460565) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x36ee801d77760eec05dba35dba3ddbb6e6000c000b1a880010000), (unpackWindows 8 3 5 0x4b0756000900ea049275240038000), c446t⟩
theorem c446tll_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tll.values = true := by
  decide +kernel
theorem c446tlr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tlr.values = true := by
  decide +kernel
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533589) c446tll c446tlr (by decide +kernel) c446tll_closed c446tlr_closed
theorem c446trl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trl.values = true := by
  decide +kernel
theorem c446trr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trr.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31406949515) c446trl c446trr (by decide +kernel) c446trl_closed c446trr_closed
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1006345460565) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 9781159207
noncomputable def c447tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3c6ee51500000008a0400046ee281000e000945400032377480000000040000380b7728000ec8ddca0ea48000281
noncomputable def c447tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1248191a5d0492c6323441248005a5d3a920646974124818c8d100011bba474124800c8d13a920632344ea4b18c8d1
noncomputable def c447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24045853) c447tll c447tlr
noncomputable def c447trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x249a000061701d4c646e980093191ba601d4000122c0750005ba60492c646974000004538200017714e080090191ba6
noncomputable def c447trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9268c63191e49a018c6475268c63191e49a000c64701d4c8dd2ec00932374bb5268003191d49a018c647
noncomputable def c447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2416669883) c447trl c447trr
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1006282283613) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xc8dc05bb19103231bb98c6018c001800140010000), (unpackWindows 6 3 5 0x900ea049275240038000), c447t⟩
theorem c447tll_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tll.values = true := by
  decide +kernel
theorem c447tlr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tlr.values = true := by
  decide +kernel
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24045853) c447tll c447tlr (by decide +kernel) c447tll_closed c447tlr_closed
theorem c447trl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trl.values = true := by
  decide +kernel
theorem c447trr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trr.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2416669883) c447trl c447trr (by decide +kernel) c447trl_closed c447trr_closed
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1006282283613) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 14901159207
noncomputable def c448tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8a04ec58000281b6960000a068bb4279868d2ec02e61a18bb4279868d2ed09e61a18bb00b98685d9f09e51000004279850000f09e60c000000001005d9e000040000380b98305d9e02e51028bb00b9868
noncomputable def c448tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5165cc27674bb4f28d3d3b165cc27658bb4f28d3da2ec5ca34f74bb1728d3da2ed3ca34f74bb0002d3d62ec000b4f68bb0002d3d00005cc28740038002615000e5cc1854003cf3061500013cc28758bb1728d3d
noncomputable def c448tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83034753) c448tll c448tlr
noncomputable def c448trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5db5984f2b80766613cae0029984f2b80760005cae00000114e0800066053825db400172b8145e613b65b6960016d94ec5e613b653b160016d94ec5cf309d905173cc2766da5cf309d905160016d96da5e613b65
noncomputable def c448trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd2ed3cc1f3d8bb4f307cfa2ed3cc1f3e8bb17307cf002909e570d8bb17307cfd2ec5cc1f3c00a00b95c35db509e568c07600b95c3d2ec0001e5d76d000058b62ec0001e5e8bb00007975db402e568c07642795c3
noncomputable def c448tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31675385227) c448trl c448trr
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3136826837465) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x84f202e7309cf302e6000140010000), (unpackWindows 11 3 5 0xbb6b4bb517662ec00500765b4b0516762c0038000), c448t⟩
theorem c448tll_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tll.values = true := by
  decide +kernel
theorem c448tlr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tlr.values = true := by
  decide +kernel
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83034753) c448tll c448tlr (by decide +kernel) c448tll_closed c448tlr_closed
theorem c448trl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448trl.values = true := by
  decide +kernel
theorem c448trr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448trr.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31675385227) c448trl c448trr (by decide +kernel) c448trl_closed c448trr_closed
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3136826837465) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 16181159207
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc03f003c8c0fe300cc300d03c3400310000033c0cc0c430cd
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 21301159207
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f003cc03f3303f830cd003c8c03300c3730310c03433c00000030c0000c40f0d
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 22581159207
noncomputable def c451tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3c6ee51500000008a0400046ee281000e000945400036377480000000040000380b7728000ed8ddca0ea48000281
noncomputable def c451tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12481b1a5d0492d6b63441248005a5d3a9206c697412481ad8d100011bba474124800d8d13a9206b6344ea4b5ad8d1
noncomputable def c451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24045853) c451tll c451tlr
noncomputable def c451trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x249a000069701d4d6c6e9800935b1ba601d4000122c0750005ba60492d6c6974000004538200017714e0800901b1ba6
noncomputable def c451trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9268d6b5b1e49a01ad6c75268d6b5b1e49a000d6c701d4d8dd2ec00936374bb52680035b1d49a01ad6c7
noncomputable def c451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2416669883) c451trl c451trr
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1006286608989) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd8dc05bb5b103631bb9ad681ad001a00140010000), (unpackWindows 6 3 5 0x900ea049275240038000), c451t⟩
theorem c451tll_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tll.values = true := by
  decide +kernel
theorem c451tlr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tlr.values = true := by
  decide +kernel
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24045853) c451tll c451tlr (by decide +kernel) c451tll_closed c451tlr_closed
theorem c451trl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451trl.values = true := by
  decide +kernel
theorem c451trr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451trr.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2416669883) c451trl c451trr (by decide +kernel) c451trl_closed c451trr_closed
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1006286608989) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 23861159207
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc37cf0d0fc370f0d3c0340f0d33c34300dc00c730313cf0000000cf0333c0000c7300d
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03fc0fccc3f3f00cfc0fe300cc03f3cc3cbc0f20c3cb00f2cc33400f2303c8c0fe
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 25141159207
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc37cf0d0fc370f0d3c0340f0d33c34300dc00c730313cf0000000cf0333c0000c7300d
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03fc0fccc3f3cc3cfc0330c3cc03f3f03fbc0f2303fb00f2cc33400f2303c8c033
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 2107559207
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8ccdf3340f230c4c0d0000031c0c7c0d
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03fb0fec0ccff2f3c83f2cfcbff2
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 14907559207
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3340f23037c0d3334c3100340310000c00c0c700d
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0fc0fec3f8033cfc8ff233cbcf20fcbff2
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 2110759207
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8ccdf3340f230c4c0d0000031c0c7c0d
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fcfccff3ffcf033f3c80fec3f83f3
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 8510759207
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc034c0df03703130c7c000000c0000c400d
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcf00f0fcf3f33fcf0fe00cfcf2c3c8cf203fb033
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 14910759207
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3340f23037c0d3334c3100340310000c00c0c700d
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3c0fc3f3cfccff3c3f803333cbcf203fb033
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 21310759207
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd3c3430dcc37f0d303703130c7cc00000cc000c7c0d
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3c0ff3f3c3cc3f33fcf0fec0cfcf2c3c8cf203f80f3
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 837159527
noncomputable def c460tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc330030c0cc3000cc0c0300c0c000000c00000303c0c0
noncomputable def c460tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cf3003c300f0033c3f303fcc0f33003cc0cf300003c
noncomputable def c460tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52416) c460tlll c460tllr
noncomputable def c460tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc40331c0cc4c3310c0c73031f0cf00031c00c4f031
noncomputable def c460tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc37030d30c37c30d0c037300dcccc4f331fccc4030d
noncomputable def c460tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c460tlrl c460tlrr
noncomputable def c460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c460tll c460tlr
noncomputable def c460trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333cbc0f2033cb0cf2003cb00f23cc37f30dcc0c8c0f2
noncomputable def c460trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0338330eccc3800ceff3c8300e0f3cb3cf23f3cb300e
noncomputable def c460trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249074) c460trll c460trlr
noncomputable def c460trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f33bccce0f33b3cce0333b0ccef033830cecc338ccce
noncomputable def c460trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3033cf0cf3333ccc0f3300cc00f3c03cfc0f3
noncomputable def c460trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261326) c460trrl c460trrr
noncomputable def c460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c460trl c460trr
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c460t⟩
theorem c460tlll_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlll.values = true := by
  decide +kernel
theorem c460tllr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tllr.values = true := by
  decide +kernel
theorem c460tll_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52416) c460tlll c460tllr (by decide +kernel) c460tlll_closed c460tllr_closed
theorem c460tlrl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlrl.values = true := by
  decide +kernel
theorem c460tlrr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlrr.values = true := by
  decide +kernel
theorem c460tlr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c460tlrl c460tlrr (by decide +kernel) c460tlrl_closed c460tlrr_closed
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c460tll c460tlr (by decide +kernel) c460tll_closed c460tlr_closed
theorem c460trll_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trll.values = true := by
  decide +kernel
theorem c460trlr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trlr.values = true := by
  decide +kernel
theorem c460trl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249074) c460trll c460trlr (by decide +kernel) c460trll_closed c460trlr_closed
theorem c460trrl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trrl.values = true := by
  decide +kernel
theorem c460trrr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trrr.values = true := by
  decide +kernel
theorem c460trr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261326) c460trrl c460trrr (by decide +kernel) c460trrl_closed c460trrr_closed
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c460trl c460trr (by decide +kernel) c460trl_closed c460trr_closed
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 853159227
noncomputable def c461tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc4030c30c33c30cc0300c00c00003000000303c00c
noncomputable def c461tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330d0c034f00dfc034c331f00c4f03100cc7c331
noncomputable def c461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c461tll c461tlr
noncomputable def c461trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf23c3cbf0f2033c830f2fcc373032003cb30f2
noncomputable def c461trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f3300cfc033303cc30ce3f3cbfcf2cc03b30ce
noncomputable def c461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c461trl c461trr
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c461t⟩
theorem c461tll_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tll.values = true := by
  decide +kernel
theorem c461tlr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tlr.values = true := by
  decide +kernel
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c461tll c461tlr (by decide +kernel) c461tll_closed c461tlr_closed
theorem c461trl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461trl.values = true := by
  decide +kernel
theorem c461trr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461trr.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c461trl c461trr (by decide +kernel) c461trl_closed c461trr_closed
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 853159267
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00c7031f0c4f0c000030ccc33f0c
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccccef338cf230c80f2c3cbcf2
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 853159287
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d00c7031f0c730c3c3300c000000c0c33f0c
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cfcce00cf033f3c8c0e03cb0f233c8cce
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 853159327
noncomputable def c464tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1893800028100000008a040039656730000f5959cc0000565674000205acac9007656b2b240000000040007600b2b2401d85acac9000856b2b24
noncomputable def c464tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x62575ad6b2609580b5ac962565ad6b2609596b5ac962560016b260958005ac9000e0009854003cace61500012b3a07589580b5ac9
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78439041) c464tll c464tlr
noncomputable def c464trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4135ad64b8ec496b592e04125ad64b8ec4d6b592e3b120016478ec480b592e3b120000e08000004538200016714e0810480b592e
noncomputable def c464trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2159592ec07616564bb002059592ec07656564bb3b135ac9768104d6b25da041202c9768ec496b25da04125ac9768076000048b
noncomputable def c464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014820971994) c464trl c464trr
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2239245277897) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xacac595ab5a96b5016b5ac8b5900b2959c00140010000), (unpackWindows 6 3 5 0x800ec041276240038000), c464t⟩
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tll.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlr.values = true := by
  decide +kernel
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78439041) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464trl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trl.values = true := by
  decide +kernel
theorem c464trr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trr.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014820971994) c464trl c464trr (by decide +kernel) c464trl_closed c464trr_closed
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2239245277897) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 853159347
noncomputable def c465tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cb3800028100000008a057575a32b346d5d68cacd1c9380002816d5c02cac9007700b2b2c000000004000005a321005d5c02cac900775a32b2c
noncomputable def c465tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72ea5959d14003c6568b972eb195a2e5cdac6568b9000e595a2e5cba96568b9736a0001c540038002715000f1909c55cda96568b9
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73671297) c465tll c465tlr
noncomputable def c465trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab9a0016b2aae4800591e3b9600164780004ad191e3b960000e08000004538272eb1959d15cdac656745ab920000e080004845382
noncomputable def c465trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6d5d68c9b6d75700b26db6d5c02c9b6d7575a326db6d5c000120c077000058bab9b2b46b28ee5cad1956ab9b2b465580775a3258b
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023757064906) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982821918533) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46562cad68c80594ad1000b19080010000), (unpackWindows 10 3 5 0x1cdab9756d5cbab807755cd3b9757240038000), c465t⟩
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tll.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlr.values = true := by
  decide +kernel
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73671297) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trl.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trr.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023757064906) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982821918533) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part077
