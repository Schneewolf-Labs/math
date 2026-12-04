import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c740M : Machine 4 := unpackMachine4 21738244477
noncomputable def c740tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaaca63595ccdee98d657159ba63595c966e98d6570002c5af50c0000000060000045af180000a0001432f7ba63595c
noncomputable def c740tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaac8131bb6cdee0000c0b37b8000ba6966e0002e980550000302ccb298d657000000032810000d78ca06f7b8000302
noncomputable def c740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3241800849756) c740tll c740tlr
noncomputable def c740trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f730000483566404c735a5990131cd62a8c000120ef790131cd6566e0026f1af2c8009bc6ccb20026f1b3790131cd6
noncomputable def c740trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x966e04c6b7f37b8131adf566e04c6b7c00281316ab0154002626ef7b800989bcdee002626ef7b8131adf
noncomputable def c740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40032151) c740trl c740trr
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22857047230) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1318b5e98b40048000), (unpackWindows 14 3 5 0x332cde592ab32cdd59be6f7bdef2cc959966f2bde402a80028000), c740t⟩
theorem c740tll_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tll.values = true := by
  decide +kernel
theorem c740tlr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tlr.values = true := by
  decide +kernel
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3241800849756) c740tll c740tlr (by decide +kernel) c740tll_closed c740tlr_closed
theorem c740trl_closed : every (GhostNGram.checkLocal c740M c740S 2) c740trl.values = true := by
  decide +kernel
theorem c740trr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740trr.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40032151) c740trl c740trr (by decide +kernel) c740trl_closed c740trr_closed
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 2) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22857047230) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 21741444477
noncomputable def c741tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14f781395342a9e04e54d1ea781395342bde04e54d0002d63350c000000006000005633180000a00014300578139534
noncomputable def c741tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaab01396d853d404e5b61ef501396d8b3d404e5b6005501396d8b3de04e54d15678139534b59e04e54d0af501396d8
noncomputable def c741tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128023360820) c741tlll c741tllr
noncomputable def c741tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaab013bb74b3d4006edd156b001bb74b5ac006edd14f5001bb7455ac04e5b62d6b01396d82bd4006edd1ef5001bb74
noncomputable def c741tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2bde9cb5ea4aa7a72d7a97a9e9cb5ea4002a72d7a901549aeedd000000032810001198ca04057a72d7a9
noncomputable def c741tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107488058228) c741tlrl c741tlrr
noncomputable def c741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107488048856) c741tll c741tlr
noncomputable def c741trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cf5272d7d92bd49cb5f654f5272d7d97bd49cb5f66d67a72d7a97bde9cb5ea6cf7a72d7a9559e9cb5ea4055272d7d9
noncomputable def c741trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7bd40027b98af50009ee653d40027b9805500003027aac9cb5f6556b272d7d9b5ac9cb5f6405526b1ece
noncomputable def c741trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733138311129) c741trll c741trlr
noncomputable def c741trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550009a9b55ba000120ed6e800048300009ac665caab0135eee7aac0003bbad6b0000eee55ac0027bb8aa30000483
noncomputable def c741trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb5ac00273ddeab0009cf755ac00273dd56e8009dd7b5ba000369c00281358ab2aba04d771caab0009cf7
noncomputable def c741trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2108426292647) c741trrl c741trrr
noncomputable def c741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3089423703782) c741trl c741trr
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1440868390825) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9c8135ac669ac40048000), (unpackWindows 20 3 5 0xb5acab59eab1556b59eab3ecf7bdef53de57bdea7954f015f67a9ef529ea2bd402a80028000), c741t⟩
theorem c741tlll_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tlll.values = true := by
  decide +kernel
theorem c741tllr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tllr.values = true := by
  decide +kernel
theorem c741tll_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128023360820) c741tlll c741tllr (by decide +kernel) c741tlll_closed c741tllr_closed
theorem c741tlrl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tlrl.values = true := by
  decide +kernel
theorem c741tlrr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tlrr.values = true := by
  decide +kernel
theorem c741tlr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107488058228) c741tlrl c741tlrr (by decide +kernel) c741tlrl_closed c741tlrr_closed
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107488048856) c741tll c741tlr (by decide +kernel) c741tll_closed c741tlr_closed
theorem c741trll_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trll.values = true := by
  decide +kernel
theorem c741trlr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trlr.values = true := by
  decide +kernel
theorem c741trl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733138311129) c741trll c741trlr (by decide +kernel) c741trll_closed c741trlr_closed
theorem c741trrl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trrl.values = true := by
  decide +kernel
theorem c741trrr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trrr.values = true := by
  decide +kernel
theorem c741trr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2108426292647) c741trrl c741trrr (by decide +kernel) c741trrl_closed c741trrr_closed
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3089423703782) c741trl c741trr (by decide +kernel) c741trl_closed c741trr_closed
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 2) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1440868390825) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 21751044477
noncomputable def c742tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcc0ff3033cc3cf33f3ccfc030f0cc000c00ff00c033f0cc
noncomputable def c742tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc7f3f103fc43ff1fc3c433f1fff3000f13c3c4f3f1
noncomputable def c742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c742tll c742tlr
noncomputable def c742trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff8c3fef0ff80ffe303fbc0fe3000bc002f00f803fe
noncomputable def c742trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cfccf3f3c00ccc0f3f03cff3f3
noncomputable def c742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249854) c742trl c742trr
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c742t⟩
theorem c742tll_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tll.values = true := by
  decide +kernel
theorem c742tlr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tlr.values = true := by
  decide +kernel
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c742tll c742tlr (by decide +kernel) c742tll_closed c742tlr_closed
theorem c742trl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trl.values = true := by
  decide +kernel
theorem c742trr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trr.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249854) c742trl c742trr (by decide +kernel) c742trl_closed c742trr_closed
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 2) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 21757444477
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffc33f30ffcf003330ff8cffe303ccc002003c40ff10cf30003003fc0300c0ff30c0fe
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 2) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 22979844477
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1bac4df16d9d62c000eb840004df12816eb00026d3000000032812eb137c5b64002a66fd44d61a99bf510002800050c0000000060316c0000180c5aa0001430bac0009b4c
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc5aa04cdeaf58b266f8d70154002666ed55000999b000a04cdeacaa30000483aa8c000120c05d0133c3eb5540000c0b58b0000c26c37404cf0f8000266f897
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26699bc0048000), (unpackWindows 11 3 5 0x186e805d37582eb1ac5b16aeb0db55402a80028000), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 2) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 22986244477
noncomputable def c745tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5b0131a36016d19ce8da94a0000a2601540000c0a94a0000302b52800028980000003281000116bca04002a62db3c00000000600002800050c000b39b6cf00004daf281
noncomputable def c745tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa52939ce93ad4a4e73a4ea52919ce93ad4a4673a4e2da919ce93a94a2633a4eb52898ce93a94a0131a4ea5280026918b6a0009a46b52804c6938b6a2633a4e
noncomputable def c745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24509889078) c745tll c745tlr
noncomputable def c745trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2da804c674e94a26339d3000a04c5aae94a01319d3b52804c674c055000989ba528002626c000262d7972a8c000120e9430000483000139b5e5ed4a000989b
noncomputable def c745trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb19cdb6c002ce736dbb52939ce74cb6a4e739d3016d39ce74cb6a46739d3016d19ce74e94a46739d32da898ce74c05b26339d3b52919ce74e94a4e739d3
noncomputable def c745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3112280734163) c745trl c745trr
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 784450665038) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9ce719cd31981319cda98b40048000), (unpackWindows 7 3 5 0x2d8b6a5a94a52802a80028000), c745t⟩
theorem c745tll_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tll.values = true := by
  decide +kernel
theorem c745tlr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tlr.values = true := by
  decide +kernel
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24509889078) c745tll c745tlr (by decide +kernel) c745tll_closed c745tlr_closed
theorem c745trl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745trl.values = true := by
  decide +kernel
theorem c745trr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745trr.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3112280734163) c745trl c745trr (by decide +kernel) c745trl_closed c745trr_closed
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 2) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 784450665038) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 22989444477
noncomputable def c746tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6f2a00279b1ad6a6efe442f2a00279b0056a6efe4400000000600002800050c000a99bf910ad6a6efe44
noncomputable def c746tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b5b77c5bc4056ddf16f12b5b77c5bc5ade013bae1000137c4a0405e013bae12b7804eeb84002ddf16f1
noncomputable def c746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c746tll c746tlr
noncomputable def c746trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x154002666ebcc0000483000099be25dade0137c3ee578000309805e0133c3e2b7804df0f8aa30000483
noncomputable def c746trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6f2a04ddfcf95e0009be32f2a04ddfcdade26ef8d72f30002773c05e26ef8d72b789bbe35dbcc0009ddf
noncomputable def c746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672348075) c746trl c746trr
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9b81334dde99bc0048000), (unpackWindows 12 3 5 0xe578d6f0ade00bc6f2a5e55ad695ad015a02a80028000), c746t⟩
theorem c746tll_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tll.values = true := by
  decide +kernel
theorem c746tlr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlr.values = true := by
  decide +kernel
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c746tll c746tlr (by decide +kernel) c746tll_closed c746tlr_closed
theorem c746trl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trl.values = true := by
  decide +kernel
theorem c746trr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trr.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672348075) c746trl c746trr (by decide +kernel) c746trl_closed c746trr_closed
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 23002244477
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0203fc4c0020cc083fcc000c0300c0cf3000f1
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0cfcccff30ffccc0f330f38cfcec00ccc3f3
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 23005444477
noncomputable def c748tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc43fcc003c403f10c3303ccc000c0300c0f03033cc
noncomputable def c748tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f38cf0e30338ccce30038cc0e33008c30233c08c30e
noncomputable def c748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c748tll c748tlr
noncomputable def c748trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cf0f330fccf00f30f0cf0333c00cc3033c30cc3333
noncomputable def c748trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc3ff3003fc0cff0cfcf0ff3333cf03f330fcccff3
noncomputable def c748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c748trl c748trr
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c748t⟩
theorem c748tll_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tll.values = true := by
  decide +kernel
theorem c748tlr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlr.values = true := by
  decide +kernel
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c748tll c748tlr (by decide +kernel) c748tll_closed c748tlr_closed
theorem c748trl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trl.values = true := by
  decide +kernel
theorem c748trr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trr.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c748trl c748trr (by decide +kernel) c748trl_closed c748trr_closed
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 2) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 23037444477
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff0cfcc3ff3c00ccc3fe33ff8c0f33000800f103fc433cc000c0300c0ff30c0fe
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 2) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 24256644477
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0b3c23f0b0f100c0c0c03c7002
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcff3c3cc3f3cfcc0ff
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 589788477
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00200380f100c0c3030300cd
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 1037788477
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc4cccf3300f103c30f000c0c30f0c0c0c
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf002003b00ec334ccd3fc7ff10337ccd
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 1165788477
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080f103370023cc0c0c00c0c300cc0f0c
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300cc33303cc00ec3083c2cf0830e
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 1229788477
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc00e00cc0f303c40cd00c0c303033002
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 541788477
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3000b00200380f100c0c3030300cd
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 605788477
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00200380f100c0c3030300cd
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 1181788477
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33003830e030b002cc0b0c203c4c0c3c3033000c0c303cc00cd
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 1245788477
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc00e00cc0f303c40cd00c0c303033002
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 573788477
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80c3c308302cc0803e0334f0c03c4f3000c0c303033002
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 637788477
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3000c30300fb302c30833e0334f0c03c4f3000c0c303033002
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 1213788477
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc03e0cf83c2cc0b0c2cf080cd3c300f13cc003030c03303033002
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 1277788477
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c00803e03cc0f100c0c3030300cd
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 6272996477
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080f103370023cc0c0c00c0c300cc0f0c
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f03cc3f3003c033c3083c2cf08333
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 12032996477
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf000b002000c0f100c0c3030300cd
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 12672996477
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f00cc00f030b002cc0b0c203c4c0c3c3033000c0c303cc00cd
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 20487396477
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc400f1c03c7f0cccc330f0ccc00c4300c303c3c0f0003c000300c0c33030c03c030cc
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003ff0038003f30008c0cdf0334c00e00334f3f1fcfc433f130fc7c3f1ccfc700cd
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 2) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 23040996477
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f030b002cc0b0c203c4c0c3c3033000c0c303cc00cd
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 24704996477
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33fc30b002cc080c303c4c0c3c3033000c0c303cc00cd
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 24832996477
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33fc308302cc080c30334f0c03c4f3000c0c303033002
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 25472996477
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0f300fc3c2cc0b0c2cf080cd3c300f13cc003030c03303033002
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 1012477
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3302c3080f103370023cc0c0c00c0c300cc0f0c
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 1028477
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3302c3080cdc0083023030f0c00c0c303cc00f1
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 68236477
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f1003c4c0f13c333300c0c333f0ccf03c000f0303c03030000c30030cc0c0300c
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f303ccc0cf30300c0cc00ef00383303f033400cd30334f3f10cfc733f1fcfc4c002
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 71436477
noncomputable def c774tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc303c3c0f00c03000f0000c03030cc0c300f0
noncomputable def c774tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f100fc703f130fc400f13c333f0ccc00c700f1
noncomputable def c774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c774tll c774tlr
noncomputable def c774trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00e30337c0cd3000800cdccfc4f3f1fcfc700cd
noncomputable def c774trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc0f33033cc0fc30300c0f030330c0c3303
noncomputable def c774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c774trl c774trr
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c774t⟩
theorem c774tll_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tll.values = true := by
  decide +kernel
theorem c774tlr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tlr.values = true := by
  decide +kernel
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c774tll c774tlr (by decide +kernel) c774tll_closed c774tlr_closed
theorem c774trl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774trl.values = true := by
  decide +kernel
theorem c774trr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774trr.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c774trl c774trr (by decide +kernel) c774trl_closed c774trr_closed
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 77836477
noncomputable def c775tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc303c3c0f00c03000f0000c03030cc0c300f0
noncomputable def c775tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f1c0fc4c3f1f0fc700f13c333f0cc003c403f1
noncomputable def c775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c775tll c775tlr
noncomputable def c775trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00ef0334c0023003b00cd3cfc7f3f100334c0cd
noncomputable def c775trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc0f33033cc0fc30300c0f030330c0c3303
noncomputable def c775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c775trl c775trr
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c775t⟩
theorem c775tll_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tll.values = true := by
  decide +kernel
theorem c775tlr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tlr.values = true := by
  decide +kernel
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c775tll c775tlr (by decide +kernel) c775tll_closed c775tlr_closed
theorem c775trl_closed : every (GhostNGram.checkLocal c775M c775S 2) c775trl.values = true := by
  decide +kernel
theorem c775trr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775trr.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c775trl c775trr (by decide +kernel) c775trl_closed c775trr_closed
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 2) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 84236477
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e0c0c3f103370023030ccc00c0c3003c00f1
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 90636477
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038303c0080cd0008c0203c4c0c33300f000c0c3000303f1
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 100236477
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c403f10c330f0ccfc330c0f0f03c33030000c03030003c0300c
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc0ff303f00f803030cc0fc0cd3000800cd3cfc7f3f130334c03e
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 116236477
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3fc0c0c3330cf000c0c3003c03f0
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f0fecffb0020fc40cd0f3703e
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 122636477
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c430c3c30ccc3cc00f000c0c300cc0c0c
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303330b03eccf80c20337002cc0b0c2
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 129036477
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3030337002303003030c00f1
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 193036477
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c20c0f30203370020308c0c3c3033000c0c303cc00f1
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 1537036477
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc008303030c0f100c0c3030300cd
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 2817036477
noncomputable def c784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0020c0c0c300c40f100c0c3030300cd
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c784t⟩
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  decide +kernel
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 4097036477
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0020c0c0c303c40cd00c0c303030002
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 7937036477
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc008303030c0f100c0c3030300cd
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 10497036477
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0020c0c0c303c40cd00c0c303030002
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 14337036477
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc008303030c0f100c0c3030300cd
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 15617036477
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf130c40f133c4c0c00c0c30f0c3c0c
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f00fc33f3cfc3033337ccdc0080c3
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 16897036477
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03fc008c020c0c0f1033400c00c0c303030002
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 22017036477
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc008303030c0f100c0c3030300cd
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 23297036477
noncomputable def c792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300ff0c2cc080c20c0c0cd3c300f13cc003030c03303033002
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  decide +kernel
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 385036477
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c20c0c0cdc00b3023030f0c00c0c303cc00f1
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 449036477
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3083030337002cc08f0c00c4f3000c0c3030300f1
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 513036477
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc308303000b002cc08f0c03c4f3000c0c3030300cd
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 577036477
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc303c00b302c308f0c03c4f3000c0c3030300cd
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 705036477
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc0cd0f370023fc0c0c00c0c3033c00f1
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 3329036477
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f133c7cf13033c0c00c0c30f0c00f1
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fccccf33f3370020ccff33
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 4609036477
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c03c4c0cf030f0c0cc0f3000c0c30f0c3f30
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f0c20ccc30fc00b3020334ccdf3340c2
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 5889036477
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccd3034cf1f3c40cd03c7c0c30c7c3000c0c3030330f1
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3c00fc03f30f03ccf33fccc333c008033cccf0f3
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 8449036477
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf1f030f0cfc33f300033c3000c0c303cc0c0c
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f0c20ccc30fc0083023337ccd000b302
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 9729036477
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf10c3c4f00c3cc300c310ccc0f330000c030303c0c0300c
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc0c2f330803330f334c0020033430cd03337c002
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 2) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 11009036477
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf10c3c4f00c0f030fc0c0f0c0fc30000c030303c0c0300c
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc302f0c08033303008cc020c334c002f000bcc02
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 2) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 2) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 2) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 12289036477
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f31003c4300c3c03033313c3c0f3f0000c030303c0c0fff0
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c0c3300ccc030f0ff34c0020033430cd0cf37c002
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 2) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 16129036477
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cff0023337ccd0ccfcf103c4cf1303003030c3c30f0300cd
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 17409036477
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133c4f0cf03030cfc30f30fcc3c3000c0c300cc0c0c
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff3083330cfc0c2c30b0023337ccdcc08cc2
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 18689036477
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340f133c7c0d3033c0c00c0c30f0c3c31
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33cfcf3c00bc330cccc3f
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 22529036477
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7c0c3c33f0c3cc3f3000c0c30f0c0c0c
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc3330cfcf3fc00b3020334ccdf3370c2
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 23809036477
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f1033c4f30c3c030330c003c433303ccc0f030000c0303000cc0300c
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33300cfcccc2f03080cc2f3308c002f00080ccd0033430cd0f334c0c2
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 2) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 25089036477
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf034330d0c3c4fc0c003c4300d3c030fc300c030f030000c030300f0c03c0c
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f00cfc0cf300ccc00f3000ffcc0230c0bc0020c334c0023300bc302
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 833036477
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333c308cc2cc080cdc0080c23c30c0c0c3033000c0c303cc00f1
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 3457036477
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370f103370cd303303100c0c30f0c00f1
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc0f0c3f30ffccccf30ccf3333ccfcf3
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 4737036477
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3334c0c3c300f10cc0f3000c0c30f0c3f30
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0fc308333c00b3020308cf3
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 8577036477
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc00833333cc0f100c0c3030300cd
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 16257036477
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c4c0c00c0c30f0c3c0c
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc3333337ccdc008cf3
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 17537036477
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccdfc3030c3c300f13030f30fcc3c3000c0c300cc3c0c
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fc33333cc33f33080c2c30b302c00bc02fc0bcc2
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 22657036477
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f0cfc333cc0b0c233ccccd03c40cd303003030c0f303c33002
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 1028236477
noncomputable def c818tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12d80cf55c94b8033ef40aad80cf55c04b8033ef436ad80067a82ab8033ef4152e00cfbd0000a0019ea00003e91914da980003260002800050c000000006000003e89180000afa25430aad80067a8
noncomputable def c818tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1448ca0400000cfa1594a4fa465b01293e9196c54a4fa465b000000032812aa4fa465b25b53e9196c0024fa465b00553e9196c94b6033d5736ad800056456d4fa465b36a93e9196c
noncomputable def c818tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1455323673948) c818tll c818tlr
noncomputable def c818trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x56d40000c0805519f4e2694a467df7c412919f7df154a467df7c405500003022aa467df7c405519f7df1002467df7c55b500cfa6d96d400676c405500cfa6d96d4033e9b76a919f7df1
noncomputable def c818trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x54b667d22ae52d99f48abdab667d22ac00299f48ab2ab667d22ac12d99f48ab94a467d391812919f4e4654a467d3918aa919f4e4696d400198f800919f4e46daa467d391800019f4483
noncomputable def c818tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1491695855166) c818trl c818trr
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1491695934897) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x19f4019efa240030000), (unpackWindows 16 3 5 0x94b6a96c12ded5b2ab729495290252daa455480094b6a56d402a80028000), c818t⟩
theorem c818tll_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tll.values = true := by
  decide +kernel
theorem c818tlr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tlr.values = true := by
  decide +kernel
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1455323673948) c818tll c818tlr (by decide +kernel) c818tll_closed c818tlr_closed
theorem c818trl_closed : every (GhostNGram.checkLocal c818M c818S 2) c818trl.values = true := by
  decide +kernel
theorem c818trr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818trr.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1491695855166) c818trl c818trr (by decide +kernel) c818trl_closed c818trr_closed
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 2) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1491695934897) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 1031436477
noncomputable def c819tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x55a200494d0002b5d56a855a2d755aa15688006534000ad72543000280066a80000000060000035c9180000a000143156880126a8
noncomputable def c819tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaab3aad8b98aac03362e4aab024d8b98aac09362e40003aad7150000000ca04000392328100000335c54aab00cd8b9
noncomputable def c819tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471216964916) c819tll c819tlr
noncomputable def c819trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5555aeb26b454000246805519aeb26015526bac9a2ab3aad7452aac0935d162ab024d7452aaceab5d140550000302
noncomputable def c819trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d1555aeadb015526bab6ed1549aeadb015556bab6c00019ae483b45466bad5ad1549aeb56b45556bad5800055ae483
noncomputable def c819tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3098013600074) c819trl c819trr
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382426200249) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd75400955ae935c66b9d56824d019ad7240030000), (unpackWindows 7 3 5 0x11558aab2ad1b45402a80028000), c819t⟩
theorem c819tll_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tll.values = true := by
  decide +kernel
theorem c819tlr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tlr.values = true := by
  decide +kernel
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471216964916) c819tll c819tlr (by decide +kernel) c819tll_closed c819tlr_closed
theorem c819trl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trl.values = true := by
  decide +kernel
theorem c819trr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trr.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3098013600074) c819trl c819trr (by decide +kernel) c819trl_closed c819trr_closed
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 2) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382426200249) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 1044236477
noncomputable def c820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf00ecc3b3020337002c3080f13c30ccc03c003030c0f3030303f1
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c820t⟩
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  decide +kernel
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 1050636477
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4f0c33300f103c000c00c0c303cc0c0c
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c30b00ecc38302000b002300b302
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 1053836477
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40cc33300f103c0c0c00c0c303cc0f0c
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf30e00ccc33003b00ec00b302c30830e
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 1060236477
noncomputable def c823tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c00cf00f3c030f0000c03030cc0c330f0
noncomputable def c823tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40ccc0f330300cccfc03ff0cffc030cc
noncomputable def c823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c823tll c823tlr
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccc333303ccccf3e30cf80f3e00cccc03e33f34c00230f3400cd3033403cd03f34033e
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c823t⟩
theorem c823tll_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tll.values = true := by
  decide +kernel
theorem c823tlr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tlr.values = true := by
  decide +kernel
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c823tll c823tlr (by decide +kernel) c823tll_closed c823tlr_closed
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 2) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 1076236477
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc03c4c0c3c30ccc03c0cf000c0c303cc0ff0
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe0ccf03eccfb0fecc0b0c203343cdc00b3c2
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 1082636477
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c430c3c30ccc3cc00f000c0c300cc0c0c
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333330b03eccf80c20337002cc0b0c2
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 1085836477
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f10334fcc33303cc03c43f03030f3000c0c3003c0f0c
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33fcc3330ffb3fe33cf33e03fb3c2cc0b0c2c0fb0fe
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 1089036477
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c20ccc0cdc00b3023030f0c00c0c303cc00f1
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 1153036477
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c20ccf30203370020308c0c3c3033000c0c303cc00f1
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 1217036477
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f3cf0b302c3083330334f0c03c4f3000c0c303033002
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 1165868477
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002cc08f0c03c40fd3cc0c0c00c0c300cc030c
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3cfccf0ec0cf333cf08fc2c308cc20f08c0e
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 10269868477
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf000b00230380f100c0c3030300fd
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 23069868477
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3038f0e030b002cc0b0c203c4c0c3c3033000c0c303cc00fd
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 7741868477
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80cfc30b002cc08c3e03c4c0c3c3033000c0c303cc00fd
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 9021868477
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3ff80cf30f83fdc008cfe03c4c0c0cc4cf000c0c303fc00fd
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 10301868477
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80cfc308302cc08c3e03f4f0c03c4f3000c0c303033002
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 23101868477
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3e3cf83c2cc0b0c2cf080fd3c300f13cc003030c03303033002
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 6273076477
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002cc08f0c03c40fd3cc0c0c00c0c300cc030c
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3f333c3cf3f3cf08fc2c308cc20f0b033
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 10263476477
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f7002003803100c0c3030300f1
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 12033076477
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f002000c00f03c40fd00c0c303030002
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 12673076477
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c00f303f0c2cc080c200cc0fd3c300f13cc003030c03303033002
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 23053876477
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4f0c03c4f3000c0c300cc0c0c
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfc0cecc080c2c30803f
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 23063476477
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff03383fdc0083ce03c4c0c0cc4cf000c0c303fc00fd
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 24449076477
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0083c330fc0f100c0c3030300fd
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 24705076477
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cff3c2cc0b0c20f0c0fd3c300f13cc003030c03303033002
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 24833076477
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cff3c2cc0b0c20f0f00203c40fd303003030c0f303c30302
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 25089076477
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008cfd3ff40f100c0c3030300fd
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 25473076477
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4f0c03c4f3000c0c300cc0c0c
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cff3c2cc0b0c20f083f3
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 1293892477
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd88ca05ef799b145c0000000ca0405799b145c7bd066c6f2112c80004542bde66c517005419b1bc8000a0019a8112c80066a0000a66c50300000000180000066c4600002800040c44940002a60af419b1bc8
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1e8900065377bd00336518a89000653701500336518054000030296500000c08af400cd9462a240336394a890015ca97a2400572a4af7b6377a1000ad8dde84057b6377a17bded8dde85e8900cd8e5
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 841877) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x336203340030000), (unpackWindows 11 3 5 0x8965e8915127bde57bc057bde82bd002a00028000), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 841877) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 2573892477
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaa2a01bd17110500002812a2001beea2a88006fba82a2a01bd170002800040c000a66bd0320a98000180000000006020a28000180000066bc60000280066a0
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaa20000143ca88000653701500000c09154000383e015003360f80540df7ac1455037deb0400000cd7950000d78ca0510500037954414000266510500037cd
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xcd7806f019a00180018000), (unpackWindows 9 3 5 0x55152a2b5440a88220a455002a00028000), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 2) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
