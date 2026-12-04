import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c954M : Machine 4 := unpackMachine4 101501357
noncomputable def c954tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9ed601c63827b5c70e8d89ed6000e3827b5bace8d82ce8e8e22e0b3a46388b89ed63c3a360b3a00788b82ce9675a2e0b3a61d68b86ed600006000000000180db4c000060005580001802ce80001030b3a0e388b8
noncomputable def c954tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb3dd9d1c2ddb76000f0b4b3d8071c2d9eda000f66400061d6715000001e1c540028003c2d00003c38a0400000032810000eb38a067b5ba318e09ed787463827b58e318e09ed718c638000059d6715
noncomputable def c954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2728874809568) c954tll c954tlr
noncomputable def c954trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa0001638059ba3876d016718e1db67b6807876d01671c47744059e1d676d016638e1db4059bad1dd1000b1c3ad340598008dd12cf63c3acd4b3d8e31c2d2cf6e8c70b4b3dc631c2d000aeb3ad340598f11dd1
noncomputable def c954trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x598003a6301663c3a96c059c70ea5b9eda0000c0cb3dba385c62cf718e1718059bacea5b2cf601e1718b3dd9d65c62cf78759718002e1d69ba2cf60001a88002d9d69ba000a01e26e8b3d8e385c6
noncomputable def c954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3770310198670) c954trl c954trr
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 772525595693) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4638747038e003c61d6b3ad18c5d188e31c3a36744038c70e1e1ceb380018000), (unpackWindows 6 3 5 0xb3dedbb01673db40028000), c954t⟩
theorem c954tll_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tll.values = true := by
  decide +kernel
theorem c954tlr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tlr.values = true := by
  decide +kernel
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2728874809568) c954tll c954tlr (by decide +kernel) c954tll_closed c954tlr_closed
theorem c954trl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954trl.values = true := by
  decide +kernel
theorem c954trr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954trr.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3770310198670) c954trl c954trr (by decide +kernel) c954trl_closed c954trr_closed
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 2) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 772525595693) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 101501377
noncomputable def c955tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300cf033cf0cfc3ff0ccc3f3000c3030f0c30f0
noncomputable def c955tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc40f133c7cf1cf33fccfc330ccf330031
noncomputable def c955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c955tll c955tlr
noncomputable def c955trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbccd3f37fcd3c37f0d3037c0d0c34ccd
noncomputable def c955trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3ff0fffef00ff033cfbf3efcc8c3ef0fbcfe
noncomputable def c955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c955trl c955trr
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c955t⟩
theorem c955tll_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tll.values = true := by
  decide +kernel
theorem c955tlr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tlr.values = true := by
  decide +kernel
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c955tll c955tlr (by decide +kernel) c955tll_closed c955tlr_closed
theorem c955trl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955trl.values = true := by
  decide +kernel
theorem c955trr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955trr.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c955trl c955trr (by decide +kernel) c955trl_closed c955trr_closed
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 101501397
noncomputable def c956tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8e5201bdf60b190df67b02c64f7d9ec239480037d82c640000c30b1d00005980000000060005480001808e520000600b1900767b0
noncomputable def c956tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb1c806fb25000001d98540028003b252c72000ec940000ecc2818e52f7bdf6000000032810000ca30a040005994615
noncomputable def c956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2445058963416) c956tll c956tlr
noncomputable def c956trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa00012380588df66650162f7d9994058800bce901623b3f324058becfcc92c72f7bec940028ecca45000afb329140588076665
noncomputable def c956trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x58800395b0162001b52c0588ecc9530162fb3254cb1c8df64be000b66522c800280768b22c7201d92f8b1cbdf64be
noncomputable def c956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763564655790) c956trl c956trr
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763579267877) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf7d86fb0076b328f7bc6f7806f7d983b300018000), (unpackWindows 4 3 5 0x2c7202c40028000), c956t⟩
theorem c956tll_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tll.values = true := by
  decide +kernel
theorem c956tlr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tlr.values = true := by
  decide +kernel
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2445058963416) c956tll c956tlr (by decide +kernel) c956tll_closed c956tlr_closed
theorem c956trl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956trl.values = true := by
  decide +kernel
theorem c956trr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956trr.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763564655790) c956trl c956trr (by decide +kernel) c956trl_closed c956trr_closed
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 2) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763579267877) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 101501457
noncomputable def c957tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb5b427a9c02d6c39ea702bd6c27a9c02d6c01ea700b5b6a189c0af5a01ea702bd68e7a9c02d6d8862700b5b000058caf5b8862700056800018000000000600a7400001803f5a0000602bd6ea189c0
noncomputable def c957tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2bd6ea139e8af5a01ce7a2bd6e2139e8ed6d3d42783b5b0f509e0af5b3d42782bd680039e8ed6d0c42780b5b6a7a9c0af5b0c42780b5b627a9c02d6d39ea702bd6e27a9c0af5ba9ea702bd68f509e0
noncomputable def c957tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3012599196096) c957tlll c957tllr
noncomputable def c957tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7a8150001a862056b65ea1881500003d40a04000000328100010c40a040006218815af5b3d4e7a2bd6c3139e8af5a3d4e7a2bd6e2739e8af5b09ce7a2bd6ce739e8af5ba9ce7a2b658000281
noncomputable def c957tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb5ece73d352d7b09cf4d7b5ec273d352d7a39cf4d4b5eea13d35ed7ba84f4d7b5e8e73d352d7b884f4d4b5e8073d35ed7a01cf4d40028003d35594e000fa84b5b431072d29fa000f4d7b5ee213d35
noncomputable def c957tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3071588764701) c957tlrl c957tlrr
noncomputable def c957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3012532058600) c957tll c957tlr
noncomputable def c957trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb5ecf50c55ed7b0c43154002cf50c55000b0c43154b5ecf53d35ed7b3d4f4d4b5ec310c552d7a3d4f4d4b5ec313d35ed7b0c4f4d4b5eea73d352d7b89cf4d7b5ee273d35ed7ba9cf4d7b5e8f53d35
noncomputable def c957trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2bdac27a875af6a39ea1d405ac27a875594e01ea1d405aea18875af6ba8621d405a8e7a875016b88621d405a8f53ed9016b3d4fb66bdaea13ed9016b883bb66bdae213ed9016b0c4fb66bdae218875
noncomputable def c957trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4079899446357) c957trll c957trlr
noncomputable def c957trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3b5ecf506ceed7b0c41b3bb5e8f506ce000ba862b08b5ec310aba000b8862b08002807aac2000a0001a3abdaea7a875b2ca0000e0abdae27a875af6b39ea1d405ae27a875016ba9ea1d4a7e800068e
noncomputable def c957trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16b3d42d8c05a8003b6b016b0c42d8ebdae218b43af6ba862d0c05a8f50b632d7ba9e9b38b5ece7a6ce2d7b89e9b38b5e8e7a6ce2d7ba861b38b5e807a6ce2d7b09e9b396538000403
noncomputable def c957trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781384255182) c957trrl c957trrr
noncomputable def c957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24375699573) c957trl c957trr
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4079898541365) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 5 0xd4f589ea73d427a1cf401eb50c62189ea63d4e189ea73c4e739ce1398e73d427884c039cf501ea10c400018000), (unpackWindows 11 3 5 0x1daf4b5e94fd2d6d5ed405ad6cb594f65940028000), c957t⟩
theorem c957tlll_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tlll.values = true := by
  decide +kernel
theorem c957tllr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tllr.values = true := by
  decide +kernel
theorem c957tll_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3012599196096) c957tlll c957tllr (by decide +kernel) c957tlll_closed c957tllr_closed
theorem c957tlrl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tlrl.values = true := by
  decide +kernel
theorem c957tlrr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tlrr.values = true := by
  decide +kernel
theorem c957tlr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3071588764701) c957tlrl c957tlrr (by decide +kernel) c957tlrl_closed c957tlrr_closed
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3012532058600) c957tll c957tlr (by decide +kernel) c957tll_closed c957tlr_closed
theorem c957trll_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trll.values = true := by
  decide +kernel
theorem c957trlr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trlr.values = true := by
  decide +kernel
theorem c957trl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4079899446357) c957trll c957trlr (by decide +kernel) c957trll_closed c957trlr_closed
theorem c957trrl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trrl.values = true := by
  decide +kernel
theorem c957trrr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trrr.values = true := by
  decide +kernel
theorem c957trr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781384255182) c957trrl c957trrr (by decide +kernel) c957trrl_closed c957trrr_closed
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24375699573) c957trl c957trr (by decide +kernel) c957trl_closed c957trr_closed
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4079898541365) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 101501477
noncomputable def c958tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xed6c01ea700b5b0e7a9c02d6da862703b5b6a189c02d6c01ea700b5b000058c2d6d886270005680001800000000060167400001803f5a0000603b5b62189c0
noncomputable def c958tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaf5ba84e7a2bd68e739e8af5a000e7a2bd680739e8af5b884e7a2bd6c3109e0af5a3d42780b5b4e7a9c02d6d09ea703b5b427a9c0ed6d39ea702bd6cf509e0
noncomputable def c958tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4078891936192) c958tlll c958tllr
noncomputable def c958tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa000f4d567e8003d35ad963d43076cb38003ea12d6da861cb400062188150001a8620540004310281af5b39ce7a0000000328100003d40a04000007a815
noncomputable def c958tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xed7b39cf4d4002c310c552d7b09cf4d7b5ec273d352d7b39cf4d7b5eea13d352d7a39cf4d7b5ee213d35ed7a01cf4d4b5ee213d352d7ba84f4d7b5e8e73d35
noncomputable def c958tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781281869109) c958tlrl c958tlrr
noncomputable def c958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3012586584552) c958tll c958tlr
noncomputable def c958trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaf6b3d4fb6405ae218875016a3d4fb66bda8f53ed9016b3d4fb6405ac30eed9016b0c4fb64b5ecf50c55ed7b0c43154002cf50c55ed7b3d43156bdac313ed9
noncomputable def c958trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa0001a3967e800068e016b39ea1d6bdace7a875ad960000e0abda8e7a875016b09ea1d6cb3807a875016ba8621d6bdaea18875016a39ea1d6bdac27a875
noncomputable def c958trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3013693507701) c958trll c958trlr
noncomputable def c958trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d7a39e9b3bb5e8e7a6ceed7ba861b38b5e807a6ceed7a01e9b38b5ee2186ceed7b8861b38002ea18ac22d7ba862ae8002e218ac2000a01eab08b5eea186ce
noncomputable def c958trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2bdacf50b63016a000edac05a8f50b63af6a3d42d8c05acf50b63b2ce000100c05ac310b63ed7b09e9b38b5ece7a6ceed7b39e9b3abdac310b63
noncomputable def c958trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781351102158) c958trrl c958trrr
noncomputable def c958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781384256186) c958trl c958trr
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781351717973) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4e7a84f439e803d6a18c43139ce1398e73d427884c039cf501ea10c400018000), (unpackWindows 10 3 5 0x3b5e96bd59fa5adabda80b5ad97659c0028000), c958t⟩
theorem c958tlll_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tlll.values = true := by
  decide +kernel
theorem c958tllr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tllr.values = true := by
  decide +kernel
theorem c958tll_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4078891936192) c958tlll c958tllr (by decide +kernel) c958tlll_closed c958tllr_closed
theorem c958tlrl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tlrl.values = true := by
  decide +kernel
theorem c958tlrr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tlrr.values = true := by
  decide +kernel
theorem c958tlr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781281869109) c958tlrl c958tlrr (by decide +kernel) c958tlrl_closed c958tlrr_closed
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3012586584552) c958tll c958tlr (by decide +kernel) c958tll_closed c958tlr_closed
theorem c958trll_closed : every (GhostNGram.checkLocal c958M c958S 2) c958trll.values = true := by
  decide +kernel
theorem c958trlr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958trlr.values = true := by
  decide +kernel
theorem c958trl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3013693507701) c958trll c958trlr (by decide +kernel) c958trll_closed c958trlr_closed
theorem c958trrl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958trrl.values = true := by
  decide +kernel
theorem c958trrr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958trrr.values = true := by
  decide +kernel
theorem c958trr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781351102158) c958trrl c958trrr (by decide +kernel) c958trrl_closed c958trrr_closed
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781384256186) c958trl c958trr (by decide +kernel) c958trl_closed c958trr_closed
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781351717973) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 101501497
noncomputable def c959tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x1674c39988b801674732388b8016740000048c01674661d68b8016748e1d68b85a76b00000180a276b000001809d126000001800000000000180dad2600000180000ab00000180dcf6b0000048c
noncomputable def c959tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x2cf6b661d18e02cf6b8e1d18e09ee74000038e02cf6b1e1cc8e02cf6bc39918e02cf6b6470e8d82cf6b7470e8d8016748c6388b801674646388b801674746388b82cf6b7330e8d82cf6b8c70e8d8
noncomputable def c959tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 24690754291896) c959tlll c959tllr
noncomputable def c959tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x787159ed6900003d990000000f0e28100000759d6715000008e1d6715000000000328100000b3ace2812cf6b746318e02cf6bc3a318e02cf6b646318e02cf6b8c6318e000000c3ace281
noncomputable def c959tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x167b73231c2d0167bc3a31c2d0167bc3991c2d0167b661d1c2d0167b8e1d1c2ddad3b00003c2d9d13b00003c2ddcf6b00f0e6250167400f0e6250000500003c2d9ee7b1e1ccc2d
noncomputable def c959tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 790037759278489) c959tlrl c959tlrr
noncomputable def c959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 791010353551584) c959tll c959tlr
noncomputable def c959trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xb373311dd1000b364711dd1000b31e1ccdd12cf7300071dd1000b3c3ad1dd1000056470eb4d000057470eb4d00005c3aceb4d0167b74631c2d0167b8c631c2d0167b7330eb4d000058c70eb4d
noncomputable def c959trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xb38c63876d000050000058e000b3c3a3876d000b36463876d000b37463876d2ce890007876d2cf73c399876d000b38c711dd1000b3661d676d9ed690007876d000b37323876d
noncomputable def c959trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 770752716241) c959trll c959trlr
noncomputable def c959trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x167b732385c60167bc3a385c60167b661d65c60167b8e1d65c60167bc39985c6000058e1d69ba00005000789ba00005759d69ba9d13b0000058e0167b00f0e9b200005661d69ba9ee7b000035c6
noncomputable def c959trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xb38c70ea5b000b300003a63000b37330ea5b000b36470ea5b000b37470ea5b2ce89000003032cf7300078a3b0167b746385c60167b8c6385c69ed6900000303000b3c3acea5b
noncomputable def c959trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 24719221032390) c959trrl c959trrr
noncomputable def c959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3849643611915662) c959trl c959trr
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 24719221005357) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 27 4 5 0x8c6387463864638c3a3873238c3998000788e1d6661d6759d68c6317463164631c3a31732318e1d1661d1c39918c70e7470e6470e7330e00f0ec3ace1e1cc0000300000), (unpackWindows 12 4 5 0x9ee7b0167b9d13bdad3b016742cf73000b3dcf6b2ce899ed690000500000), c959t⟩
theorem c959tlll_closed : every (GhostNGram.checkLocal c959M c959S 3) c959tlll.values = true := by
  decide +kernel
theorem c959tllr_closed : every (GhostNGram.checkLocal c959M c959S 3) c959tllr.values = true := by
  decide +kernel
theorem c959tll_closed : every (GhostNGram.checkLocal c959M c959S 3) c959tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 24690754291896) c959tlll c959tllr (by decide +kernel) c959tlll_closed c959tllr_closed
theorem c959tlrl_closed : every (GhostNGram.checkLocal c959M c959S 3) c959tlrl.values = true := by
  decide +kernel
theorem c959tlrr_closed : every (GhostNGram.checkLocal c959M c959S 3) c959tlrr.values = true := by
  decide +kernel
theorem c959tlr_closed : every (GhostNGram.checkLocal c959M c959S 3) c959tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 790037759278489) c959tlrl c959tlrr (by decide +kernel) c959tlrl_closed c959tlrr_closed
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 3) c959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 791010353551584) c959tll c959tlr (by decide +kernel) c959tll_closed c959tlr_closed
theorem c959trll_closed : every (GhostNGram.checkLocal c959M c959S 3) c959trll.values = true := by
  decide +kernel
theorem c959trlr_closed : every (GhostNGram.checkLocal c959M c959S 3) c959trlr.values = true := by
  decide +kernel
theorem c959trl_closed : every (GhostNGram.checkLocal c959M c959S 3) c959trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 770752716241) c959trll c959trlr (by decide +kernel) c959trll_closed c959trlr_closed
theorem c959trrl_closed : every (GhostNGram.checkLocal c959M c959S 3) c959trrl.values = true := by
  decide +kernel
theorem c959trrr_closed : every (GhostNGram.checkLocal c959M c959S 3) c959trrr.values = true := by
  decide +kernel
theorem c959trr_closed : every (GhostNGram.checkLocal c959M c959S 3) c959trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 24719221032390) c959trrl c959trrr (by decide +kernel) c959trrl_closed c959trrr_closed
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 3) c959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3849643611915662) c959trl c959trr (by decide +kernel) c959trl_closed c959trr_closed
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 3) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 24719221005357) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 101501537
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc31003c7c0fcf0ff3cffc3cfc0fff0000c0f0303c3c3c03c
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff0c303e3c30cf3c30ff34333203c3430cd0cf343f32
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 101501557
noncomputable def c961tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303cf0f3cf0cfc3ff0ccc3f3000c3030f0c30f0
noncomputable def c961tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c7cf1cff3ffcfcf30fcf3f0031
noncomputable def c961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c961tll c961tlr
noncomputable def c961trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd30c8ccdf334fcd0c34f0d0034c0df037f0d
noncomputable def c961trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc3fcfbcfe30fbc3e3cfbffe
noncomputable def c961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c961trl c961trr
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c961t⟩
theorem c961tll_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tll.values = true := by
  decide +kernel
theorem c961tlr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tlr.values = true := by
  decide +kernel
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c961tll c961tlr (by decide +kernel) c961tll_closed c961tlr_closed
theorem c961trl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961trl.values = true := by
  decide +kernel
theorem c961trr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961trr.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c961trl c961trr (by decide +kernel) c961trl_closed c961trr_closed
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 101501597
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c30c30cd0ccc8303e030c400f1000c0f030f00f0030d
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 2) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 165501217
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00d00c34fc31ff0c400f13c0c7f031000c0f030f00c40c31
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c3fc30c303e3c00ff003fc0c833320c33730cdcc0cbf332
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 2) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 1509501217
noncomputable def c964tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4150515000001c945400000032810000a828a040000e4a2816dce0000601cd400001800000000060005380001806b8e0000602ad40000180
noncomputable def c964tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cd72a0a835ab5ca82a0d5b568003ba1000aa82a0d4ad72a0a835736e000e476adb800391d2b5c000e475cd7000391dab5c000e475ae68003ba1
noncomputable def c964tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103261) c964tlll c964tllr
noncomputable def c964tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ae6c150ab96d5b0542ae5cda8e4a835ab6a392a0d4056c150ab9735c392a0d6ad70e4a835736aa82a0d6adaaa0a8352b5c392a0d4ada8e4a835
noncomputable def c964tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6b9b2541555ae6c1505556d5b0541554056c9505556b9a01caae5b568072ab96b9b2542ae5b56c950ab9015a01caae4056c150555
noncomputable def c964tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23296543417) c964tlrl c964tlrr
noncomputable def c964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745891997749) c964tll c964tlr
noncomputable def c964trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cd741506aa000b2541aaaadb800038e000b0541aa8ad741506aa2b5c0000e39cd7000038e6b9a01c9575b56807255d000a0000e39cdb800038e
noncomputable def c964trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x735c3929b08adaaa0a6c2736aa829b0aadaaa0a6c2735c01c9aa9cd72a0a6c2735d2541aa800280726aa2b5c01c9aaaad72a0a6c2
noncomputable def c964trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744985265834) c964trll c964trlr
noncomputable def c964trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b56800040f6b9b0541cadcda80036caab6a000db29ae6800040f735c000db2aad700036ca2b6a3929b09cda8e4a6c2ab6a3929b08ada80036ca
noncomputable def c964trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6b9a000dd2c0568e4a7436b9a3929d0c056800374b6d5a01c9cac056aa0a7436b9b2541cadb56c95072b6b9a01c9cadae6aa0a743
noncomputable def c964trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878714025771) c964trrl c964trrr
noncomputable def c964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943946630850) c964trl c964trr
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878722413909) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1ca4a841501c94a8280018000), (unpackWindows 13 3 5 0x55b7736f56d5cda95b5ab5ce6b8ad736ad6b9a02b40028000), c964t⟩
theorem c964tlll_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlll.values = true := by
  decide +kernel
theorem c964tllr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tllr.values = true := by
  decide +kernel
theorem c964tll_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103261) c964tlll c964tllr (by decide +kernel) c964tlll_closed c964tllr_closed
theorem c964tlrl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlrl.values = true := by
  decide +kernel
theorem c964tlrr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlrr.values = true := by
  decide +kernel
theorem c964tlr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23296543417) c964tlrl c964tlrr (by decide +kernel) c964tlrl_closed c964tlrr_closed
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745891997749) c964tll c964tlr (by decide +kernel) c964tll_closed c964tlr_closed
theorem c964trll_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trll.values = true := by
  decide +kernel
theorem c964trlr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trlr.values = true := by
  decide +kernel
theorem c964trl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744985265834) c964trll c964trlr (by decide +kernel) c964trll_closed c964trlr_closed
theorem c964trrl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trrl.values = true := by
  decide +kernel
theorem c964trrr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trrr.values = true := by
  decide +kernel
theorem c964trr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878714025771) c964trrl c964trrr (by decide +kernel) c964trrl_closed c964trrr_closed
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943946630850) c964trl c964trr (by decide +kernel) c964trl_closed c964trr_closed
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878722413909) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 2789501217
noncomputable def c965tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc310f0c73c313f0c7c031000c330303c0c00c31
noncomputable def c965tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30334c30df0c3400f1cccc4f331fccc4030d
noncomputable def c965tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c965tll c965tlr
noncomputable def c965trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc833323cccbc0320c33730cd300cb3032
noncomputable def c965trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03cf0c3fc30f3003fc3cbc03e0c0f8f003
noncomputable def c965tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c965trl c965trr
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c965t⟩
theorem c965tll_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tll.values = true := by
  decide +kernel
theorem c965tlr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tlr.values = true := by
  decide +kernel
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c965tll c965tlr (by decide +kernel) c965tll_closed c965tlr_closed
theorem c965trl_closed : every (GhostNGram.checkLocal c965M c965S 2) c965trl.values = true := by
  decide +kernel
theorem c965trr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965trr.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c965trl c965trr (by decide +kernel) c965trl_closed c965trr_closed
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 2) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 4069501217
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c34030d30c37f331cccc4f331003c7fc31cf0c4fc31030c40030cc0c0f0300f0c43331
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc03cf0c3fc30c303efc3cbc03ecc00ff3320ccc8f332300cbc0cd0c33730cdf00c8f0f2
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 2) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 5349501217
noncomputable def c967tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c7cc310f0c73c31030c70c31000c330303c0c0cc31
noncomputable def c967tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30dc03c4030dc0c37f3310ccc733313ccc400f1
noncomputable def c967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261169) c967tll c967tlr
noncomputable def c967trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc83332cccc8f332cc337003230337c0cd0c334c032
noncomputable def c967trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00fcc00cf0c3fc30fc003fc3cbc03e0c0f83003
noncomputable def c967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c967trl c967trr
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c967t⟩
theorem c967tll_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tll.values = true := by
  decide +kernel
theorem c967tlr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tlr.values = true := by
  decide +kernel
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261169) c967tll c967tlr (by decide +kernel) c967tll_closed c967tlr_closed
theorem c967trl_closed : every (GhostNGram.checkLocal c967M c967S 2) c967trl.values = true := by
  decide +kernel
theorem c967trr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967trr.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c967trl c967trr (by decide +kernel) c967trl_closed c967trr_closed
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 2) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
