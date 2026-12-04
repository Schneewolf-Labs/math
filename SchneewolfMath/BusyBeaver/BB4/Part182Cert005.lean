import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part182
noncomputable def c672M : Machine 4 := unpackMachine4 12348965277
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f8f03e3c30b30f1c000bf0c2c03c7f331003c43331000c3c00ccccc430f1
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33f30cf0033f030ff0c3f00cff0ccc0333c0cccfc33c30cfcc33ff0cc030f
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 2) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 12348965297
noncomputable def c673tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9f7cb5af6e13df396bdb89f7c05af6e13df2d6bdb86f7cb5af6e27df000bdb84f7c05af6e13df000bdb80000000060125300001806f7c002f6e1bdf016bdb8
noncomputable def c673tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12b73bb87be6adceee10000000ca0689280038990012002fae53df0000a5c4f7cb73b781bdf39cbdb89f7ce5af6e13df39cbdb89f7ce72f6e3d448000281
noncomputable def c673tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1915347189176) c673tlll c673tllr
noncomputable def c673tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xecfae5ee3e409eb9db8f9ecfab5ee3e409eb97b8f9f37ae5ee3e7b3e817b8f9027ab5ee3e409e817b8f900120bbbb84004bb0eee1f37a05ee3e7cdead7b8f9
noncomputable def c673tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9eb96ef3af37ae5bbce809ead6ef3af37ab5bbcebb3ead6ef3a027a05bbcebcde816ef3a000a0001639258800058e027a0002ebbb3e816ef3a
noncomputable def c673tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2788104864514) c673tlrl c673tlrr
noncomputable def c673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1364102803169) c673tll c673tlr
noncomputable def c673trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9f62b5ad7b93d8b96b5ee9f6205ad7b93d8ad6b5ee6f62b5ad7ba7d8800b5ee4f6205ad7b93d8800b5ee027a005fce809eb9d8f3a6f62002d7b9bd8816b5ee
noncomputable def c673trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2dc5fd44816e7170000e76120c0005dd84830001876120d3d8adce5eeefa8000120dbd8b9cb5ee9f62e5ad7b93d8b9cb5ee9f62e72d7b8000016e483
noncomputable def c673trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1913602356718) c673trll c673trlr
noncomputable def c673trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xecfab5add1c09eb96b747ecfa05add1c09ead6b747f37ab5add1e892800b747027a05add1c0003b0ec27efa8b73b09c00002eec274f7cb73b0dfcde816b747
noncomputable def c673trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4b9d8777027ae7627ed3d9ad6e7770012e5b9ddc00480177774f7ce761b4c004ad6e777ecfae5add1c09eb9cb747027ab73b13fbe6ad6e777
noncomputable def c673trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4182955702087) c673trrl c673trrr
noncomputable def c673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48032807) c673trl c673trr
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4071286566714) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1cec0017761c0bb96e7396e5adc05b9ce5b96b5ad605ac0058000), (unpackWindows 11 3 5 0x9efbb3ef9bd027bdf513d9f7cdf51200268928000), c673t⟩
theorem c673tlll_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tlll.values = true := by
  decide +kernel
theorem c673tllr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tllr.values = true := by
  decide +kernel
theorem c673tll_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1915347189176) c673tlll c673tllr (by decide +kernel) c673tlll_closed c673tllr_closed
theorem c673tlrl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tlrl.values = true := by
  decide +kernel
theorem c673tlrr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tlrr.values = true := by
  decide +kernel
theorem c673tlr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2788104864514) c673tlrl c673tlrr (by decide +kernel) c673tlrl_closed c673tlrr_closed
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1364102803169) c673tll c673tlr (by decide +kernel) c673tll_closed c673tlr_closed
theorem c673trll_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trll.values = true := by
  decide +kernel
theorem c673trlr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trlr.values = true := by
  decide +kernel
theorem c673trl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1913602356718) c673trll c673trlr (by decide +kernel) c673trll_closed c673trlr_closed
theorem c673trrl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trrl.values = true := by
  decide +kernel
theorem c673trrr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trrr.values = true := by
  decide +kernel
theorem c673trr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4182955702087) c673trrl c673trrr (by decide +kernel) c673trrl_closed c673trrr_closed
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48032807) c673trl c673trr (by decide +kernel) c673trl_closed c673trr_closed
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4071286566714) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 12348965457
noncomputable def c674tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13df396bdb89f7c05af6e13df2d6bdb89f7cb5af6e27df000bdb800000000602a5300001804f7c002f6e13df016bdb8
noncomputable def c674tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4800beb90000000ca07d5280038994f66b73bac53df2dcede04f7ce72f6e27df39cbdb84f7c0002b73bea8000281
noncomputable def c674tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2739980910008) c674tlll c674tllr
noncomputable def c674tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9eb9db8f9ecfab5ee3e409eb97b8f9ecfae5ee3e7b3e817b8f900120bbbb84004bb0eee1027a05ee3e409ead7b8f9
noncomputable def c674tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x27ae5bbce809ead6ef3aecfab5bbce809e816ef3a000a000163aa58800058e027a0002ebbb3e816ef3a
noncomputable def c674tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4214034006786) c674tlrl c674tlrr
noncomputable def c674tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1255993057) c674tll c674tlr
noncomputable def c674trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13d8b96b5ee9f6205ad7b93d8ad6b5ee9f62b5ad7ba7d8800b5ee027a005fce809eb9d8f3a4f62002d7b93d8816b5ee
noncomputable def c674trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bea816e7170001776120c00061d84830000002dc5c000016e4834f62e72d7ba7d8b9cb5ee4f62b7397b800039d8483
noncomputable def c674trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2738236077550) c674trll c674trlr
noncomputable def c674trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b3eb96b747027ab5add1fb3ead6b747027ae5add1c09e816b74700000bbb09c0003b0ec27f54a002dd1fb3e816b747
noncomputable def c674trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x27ae7327ec00480177770012e761ddd3d9ad6e777027ab73b13d3df2dce6570012b5b9ddc004b96e777
noncomputable def c674trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42607621959) c674trrl c674trrr
noncomputable def c674tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48032807) c674trl c674trr
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4071286566714) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1cec0017761c0bb96e7396e5adc05b9ce5b96b5ad605ac0058000), (unpackWindows 8 3 5 0x4f7dd9f409ef7d54f660027d528000), c674t⟩
theorem c674tlll_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tlll.values = true := by
  decide +kernel
theorem c674tllr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tllr.values = true := by
  decide +kernel
theorem c674tll_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2739980910008) c674tlll c674tllr (by decide +kernel) c674tlll_closed c674tllr_closed
theorem c674tlrl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tlrl.values = true := by
  decide +kernel
theorem c674tlrr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tlrr.values = true := by
  decide +kernel
theorem c674tlr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4214034006786) c674tlrl c674tlrr (by decide +kernel) c674tlrl_closed c674tlrr_closed
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1255993057) c674tll c674tlr (by decide +kernel) c674tll_closed c674tlr_closed
theorem c674trll_closed : every (GhostNGram.checkLocal c674M c674S 2) c674trll.values = true := by
  decide +kernel
theorem c674trlr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674trlr.values = true := by
  decide +kernel
theorem c674trl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2738236077550) c674trll c674trlr (by decide +kernel) c674trll_closed c674trlr_closed
theorem c674trrl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674trrl.values = true := by
  decide +kernel
theorem c674trrr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674trrr.values = true := by
  decide +kernel
theorem c674trr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42607621959) c674trrl c674trrr (by decide +kernel) c674trrl_closed c674trrr_closed
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48032807) c674trl c674trr (by decide +kernel) c674trl_closed c674trr_closed
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4071286566714) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 12348965497
noncomputable def c675tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4f7ce72f6e13df396bdb84f7cb72f6e13df016bdb80000000060125300001804f7c002f6e13df2d6bdb8
noncomputable def c675tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4f66e763ac40000003281aa4a000e2653df2dcede09f7cb5bb6e27df396edb84f7c0002b73d548000281
noncomputable def c675tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2739922202040) c675tlll c675tllr
noncomputable def c675tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x27ae76e3e409eb97b8f9ecfab76e3e409e817b8f90012b73bb8400482eeee10012ec3bb8409ead7b8f9
noncomputable def c675tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x27ae763ce809eb96ef3a027a005fce809e816ef3a000a0001639258800058e027a0002eb809ead6ef3a
noncomputable def c675tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2925543817986) c675tlrl c675tlrr
noncomputable def c675tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208008377) c675tll c675tlr
noncomputable def c675trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9f62b5b97b93d8b9cb5ee9f6205b97b93d8b96b5ee4f62002d7b93d8816b5ee4f62b5ad7b93d8adcb5ee
noncomputable def c675trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf55205b9c5c00061d84830000002dc5c00039d84834f62b7397bbbea8000483000005b920c0005dd8483
noncomputable def c675trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2738236089838) c675trll c675trlr
noncomputable def c675trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xecfab72dd1c09ead6b747027ae5add1ea92800b747efaab73b09c00002eec270000ec3b09c09e816b747
noncomputable def c675trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x27aec327ec00480177770012e761ddc004b96e777027ab73b13d3df39d86570012b5b9ddd3d9b96e777
noncomputable def c675trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42607621959) c675trrl c675trrr
noncomputable def c675tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48032807) c675trl c675trr
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4071274377058) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xe76000bbb0e05dcb739cb72d6e02dce72d6e5b96b5ad605ac0058000), (unpackWindows 9 3 5 0x27beecfa04f7beaa7b3f5520026a928000), c675t⟩
theorem c675tlll_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tlll.values = true := by
  decide +kernel
theorem c675tllr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tllr.values = true := by
  decide +kernel
theorem c675tll_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2739922202040) c675tlll c675tllr (by decide +kernel) c675tlll_closed c675tllr_closed
theorem c675tlrl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tlrl.values = true := by
  decide +kernel
theorem c675tlrr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tlrr.values = true := by
  decide +kernel
theorem c675tlr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2925543817986) c675tlrl c675tlrr (by decide +kernel) c675tlrl_closed c675tlrr_closed
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208008377) c675tll c675tlr (by decide +kernel) c675tll_closed c675tlr_closed
theorem c675trll_closed : every (GhostNGram.checkLocal c675M c675S 2) c675trll.values = true := by
  decide +kernel
theorem c675trlr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675trlr.values = true := by
  decide +kernel
theorem c675trl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2738236089838) c675trll c675trlr (by decide +kernel) c675trll_closed c675trlr_closed
theorem c675trrl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675trrl.values = true := by
  decide +kernel
theorem c675trrr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675trrr.values = true := by
  decide +kernel
theorem c675trr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42607621959) c675trrl c675trrr (by decide +kernel) c675trrl_closed c675trrr_closed
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48032807) c675trl c675trr (by decide +kernel) c675trl_closed c675trr_closed
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4071274377058) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 12349133217
noncomputable def c676tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31778013ba97df0004eea71778009ba93dde004eea5f778013ba9000e0026ea4f778009ba900000000602f8800001800000000ca05f778009ba9
noncomputable def c676tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x317c5154ba93df0000db05f77d154ba9c5df4552ea5f7c5154ba97df13552ea717c4d54ba93ddf3552ea5f77cd54ba9c5df3552ea4f77d154ba9
noncomputable def c676tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3400540437417) c676tlll c676tllr
noncomputable def c676tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800048ebe1a0001238003aa8abd13df0aa2af4717c2a8abd1000e09aaf44f7c026abd1c5f0000db04f7c000084dc5f0000213717c026abd1
noncomputable def c676tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2efb826ac52be2e09ab14af8bd154c2abbee000273af8b80009ce01ef35530aaf8bcd54c2abbee000269807b8013c2abe2e004f0a807bd154c2a
noncomputable def c676tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33151781286) c676tlrl c676tlrr
noncomputable def c676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163589789377) c676tll c676tlr
noncomputable def c676trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x317c000953701ee09aa8fc0002a8aa1f3df000254ddf7c000953700014550e0c0000009517be2eaa2b148000012a38300013550e0c000026aa1f
noncomputable def c676trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f7c001355fc5f0004d57df77801355fc5de004d57cf7c001355fbe2eaa2a8fc003801355fbe2e09aa8fc07baa8aa3fbbeeaa2a8fcf77801355f
noncomputable def c676trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228609980991) c676trll c676trlr
noncomputable def c676trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3177d15455f3df1455157c003d15455f3ddf455157df77d15455f3df1355157df7c4d5455f3ddf355157df77cd5455fc5df355157f17c4d5455f
noncomputable def c676trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe2eaa29f8ef8b826a7e301eeaa29f8eefbaa8a7e3be2e04a9f8c07b826a7e3c5f1455157c07b812a7e3bbee04a9f8eefb826a7e3
noncomputable def c676trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163675055455) c676trrl c676trrr
noncomputable def c676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020609887) c676trl c676trr
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228652055634) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x145526aa0013551409a80048000), (unpackWindows 11 3 5 0x18be1f7c1ef8be2f77dc07be2ef7dde7bbc0038000), c676t⟩
theorem c676tlll_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tlll.values = true := by
  decide +kernel
theorem c676tllr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tllr.values = true := by
  decide +kernel
theorem c676tll_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3400540437417) c676tlll c676tllr (by decide +kernel) c676tlll_closed c676tllr_closed
theorem c676tlrl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tlrl.values = true := by
  decide +kernel
theorem c676tlrr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tlrr.values = true := by
  decide +kernel
theorem c676tlr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33151781286) c676tlrl c676tlrr (by decide +kernel) c676tlrl_closed c676tlrr_closed
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163589789377) c676tll c676tlr (by decide +kernel) c676tll_closed c676tlr_closed
theorem c676trll_closed : every (GhostNGram.checkLocal c676M c676S 2) c676trll.values = true := by
  decide +kernel
theorem c676trlr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676trlr.values = true := by
  decide +kernel
theorem c676trl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228609980991) c676trll c676trlr (by decide +kernel) c676trll_closed c676trlr_closed
theorem c676trrl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676trrl.values = true := by
  decide +kernel
theorem c676trrr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676trrr.values = true := by
  decide +kernel
theorem c676trr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163675055455) c676trrl c676trrr (by decide +kernel) c676trrl_closed c676trrr_closed
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020609887) c676trl c676trr (by decide +kernel) c676trl_closed c676trr_closed
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228652055634) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 12349293217
noncomputable def c677tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3187800084d3dde04aaf44f77800084dbe1e000db0718780036c17dde00021340038009ba93dde000db070f8000018000000000602ef800001800000000ca05f7780036c1
noncomputable def c677tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc3da000123807b80009a6c61eaa2af44002800048ebbda0001238f77aa8abd17ddeaa2af44003826abd1be1e04aaf47187812abd1000eaa2af46f87aa8abd1
noncomputable def c677tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2162383039441) c677tlll c677tllr
noncomputable def c677tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc63095530a807bd154c2abbee95530ab0fba554c2abe3095530ab18c0009c2a01ee004f0ab0fb8009c2ac630000269aefb8009c2abe3000270a807ba554c2a
noncomputable def c677tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4a8e0c0004d543833df0aa2b149f7c2a8ac52c630aa2b148f7c012ac527df004ab14b18c5154c2ac3ef45530aaf8c5154c2a3df0000273b18c012ac52
noncomputable def c677tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228692728874) c677tlrl c677tlrr
noncomputable def c677tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163589777830) c677tll c677tlr
noncomputable def c677trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3df004aa8fdf7c012aa3f01ee04aa8feefb812aa3fc3ee04aa8fdf778009537be1e00254dc0002a8aa1f0000002545c000026aa1f3dde00254df1878009537
noncomputable def c677trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3dde955157df77a55455fc630aa2a8fc003801355f000e955157cf7c2a8aa3f7df0aa2a8feefbaa8aa3fc63004aa8fc07baa8aa3fc3eeaa2a8fef8c2a8aa3f
noncomputable def c677trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3267397593663) c677trll c677trlr
noncomputable def c677trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc630004df8c07ba5547e3bbee004df8f0fb80137e3be30004df8ef87d15455fc61f455157cf77d15455fc61e955157c003d15455f7ddf455157c07b80137e3
noncomputable def c677trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbe314551f8f18c51547e3c3ef4551f8cf7c51547e37df14551f8f18c25547e301ef4551f8df7c25547e3c3ee9551f8cf7c25547e3be309551f8eefbd1547e3
noncomputable def c677trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228646590435) c677trrl c677trrr
noncomputable def c677tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3266227553631) c677trl c677trr
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85279619) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa2a89550009aa8a04d404a80048000), (unpackWindows 13 3 5 0x6318be30fbe0f7c61f7bbee03df187df0f7dde7bbc0038000), c677t⟩
theorem c677tlll_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tlll.values = true := by
  decide +kernel
theorem c677tllr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tllr.values = true := by
  decide +kernel
theorem c677tll_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2162383039441) c677tlll c677tllr (by decide +kernel) c677tlll_closed c677tllr_closed
theorem c677tlrl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tlrl.values = true := by
  decide +kernel
theorem c677tlrr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tlrr.values = true := by
  decide +kernel
theorem c677tlr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228692728874) c677tlrl c677tlrr (by decide +kernel) c677tlrl_closed c677tlrr_closed
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163589777830) c677tll c677tlr (by decide +kernel) c677tll_closed c677tlr_closed
theorem c677trll_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trll.values = true := by
  decide +kernel
theorem c677trlr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trlr.values = true := by
  decide +kernel
theorem c677trl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3267397593663) c677trll c677trlr (by decide +kernel) c677trll_closed c677trlr_closed
theorem c677trrl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trrl.values = true := by
  decide +kernel
theorem c677trrr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trrr.values = true := by
  decide +kernel
theorem c677trr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228646590435) c677trrl c677trrr (by decide +kernel) c677trrl_closed c677trrr_closed
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3266227553631) c677trl c677trr (by decide +kernel) c677trl_closed c677trr_closed
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85279619) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 12349445217
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303e3c0f8f0c23c00bf002fc30bf331003c7f031000c330310ccc430f1
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33f30cf00c3fc30f0033ffc3300ccc0c333c0cff0333f0cfc00f
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 12349765337
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc080f133c7c023c30c3100c000c3030f31
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ccc30f033ff3e30fbc3e3cf8033
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 12349765537
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc2fc0bcc23fc4cf10fc7c023cc40fc30c4c3c00c03f03cf00f1
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033c3330c3cccffffbcfe3ffbf3ef0f8f3e33f8033
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 12349765597
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0203c4cf1f008c3100c0c3c3cf0f31
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ccc30f033ff3e30fbc3e3cf8033
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 12350085217
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30bc02fc080f100c0c313cc4cf1
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30f033c033f0f8f3efcf8333
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 12350565337
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c030f0033c0c330c0f8f03e00ccc30f10ccc400f13c030003000030300cfc030f0f2
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 12350565377
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0c33c03333c0f80c3300c3c30f13c3c83331000c3f00c003c4303e
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 12350565537
noncomputable def c685tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc0cff0f3fcfcff0f0fc000c00ff0fc0f3f0fc
noncomputable def c685tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff10c3c433f103fc43f313fff3fffc0ccc400f1
noncomputable def c685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c685tll c685tlr
noncomputable def c685trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffe0cff8f3fe0fff8f03e3cfc8fff20c0f8f0fe
noncomputable def c685trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0c33c33cf03f3c0f0f00ccc0f3300c3c00cf
noncomputable def c685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c685trl c685trr
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c685t⟩
theorem c685tll_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tll.values = true := by
  decide +kernel
theorem c685tlr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tlr.values = true := by
  decide +kernel
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c685tll c685tlr (by decide +kernel) c685tll_closed c685tlr_closed
theorem c685trl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685trl.values = true := by
  decide +kernel
theorem c685trr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685trr.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c685trl c685trr (by decide +kernel) c685trl_closed c685trr_closed
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 12350565577
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc8fff2003c430f13c3cbfffc0ccc7f0fc000c3f03cfcff03f31
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf03c3c00cf0c33c0c3300cccf3fe3c0f8f0fe3fff8030f
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 2) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 12350733217
noncomputable def c687tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3df2000db0737c812abb93df2a72aee737ca9cabb9cdf200020940038009ba900000000602f9800001800000000ca04f7c812abb9
noncomputable def c687tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1eee53b2aaf9b8009caa01ee953b2aaf9ba54ecaa000a000123af96800048e3df20002134003a9cabd1000e09aaf4407b80009a6
noncomputable def c687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538113541825) c687tll c687tlr
noncomputable def c687trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe953957c000026aa1f3df200254df37c800953700013550e0c000000951701ee004f2a8000012a3830000e550e0c00029caa1f
noncomputable def c687trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f9ba9ca76701ee04a9d9ef9b812a76701eea729d9f37cb94e55fcdf2953957c003b94e55f3df2e53957c003801355f
noncomputable def c687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1064251483487) c687trl c687trr
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271617211562) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x26e5392a7026a539404a80048000), (unpackWindows 6 3 5 0x337c9ef9be6e03dc0038000), c687t⟩
theorem c687tll_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tll.values = true := by
  decide +kernel
theorem c687tlr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tlr.values = true := by
  decide +kernel
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538113541825) c687tll c687tlr (by decide +kernel) c687tll_closed c687tlr_closed
theorem c687trl_closed : every (GhostNGram.checkLocal c687M c687S 2) c687trl.values = true := by
  decide +kernel
theorem c687trr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687trr.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1064251483487) c687trl c687trr (by decide +kernel) c687trl_closed c687trr_closed
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 2) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271617211562) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 12351045217
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e3c0f8f032fc0c8f0f20ccc400f1000c03031fc0c430f1
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33ff00f00c3c00cf0003c300ffc0cc0c3300cccf00f
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 2) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 12351365337
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf233c4ff1f0c8c313cc4ccc00c030c3f300f1
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0ccc30f033fcfefff8f3e30fbc3efcf8033
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 12351365537
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2fccbcf23fc4cf10fc7c323cc4ffc30c4cfc00c03f00ff00f1
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033c3330c3cccffffbcfe3ffbf3ef0f8f3e33f8033
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 12351365597
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cbff23fc7c32fcc8f3103c4ffc00c0cfc30c4cf1
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf0c3c0cf333fffe00cff3ef0f8f3ef3f8333
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 12351685217
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3efccbcf2ffc8cf13fc4f3100c0c3103c7c32
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf0c3c0cf333fffe00cfcfefcf8cfe3ff8333
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 12412965257
noncomputable def c693tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9d2d6bcb8d374b5af2e009d016bcb8d37405af2e133d016bcb80274002f2e34dd000bcb8000000006028530000180027400028b133d000bcb8
noncomputable def c693tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4ea80000a0409d016ecd80274b5bb36009d396ecd80274b72f2e34dd2dcbcb80274e5af2e34dd396bcb84cf4e5af2e133d2dcbcb8
noncomputable def c693tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1322092248248) c693tlll c693tllr
noncomputable def c693tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x266e5e63a4099ad798e90012e5e63a53a6b9798e9026605e63a4004ad798e9d50a000e26400481798e94e9a05e63a53a6ad798e9
noncomputable def c693tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12b5bb5693a6b96ed3a001205bb568099816ed5a0012002f4e93a6816ed3ad50a0000c08002800058ea16200016393a6ad6ed3a
noncomputable def c693tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1256036585) c693tlrl c693tlrr
noncomputable def c693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c693tll c693tlr
noncomputable def c693trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x98ad6b5e6d362b5ad798098816b5e6d36205ad799338816b5e60262002d79b4d8800b5e60012e5bb568099b96ed5a0012b75b569338800b5e6
noncomputable def c693trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b920c098816e5e60262b5b9798098b96e5e60262b72d79b4d8adcb5e60262e5ad79b4d8b96b5e64ce2e5ad799338adcb5e6
noncomputable def c693trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1320884286950) c693trll c693trlr
noncomputable def c693trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4e9a05add1c09d2d6eb37d50a002dd1c004816b7470000b5bac9c000396eb270000eb5920c000000b7174ea805b9c5c0002dd6b27
noncomputable def c693trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12b75a7ac004adcb7470012b5bad3c09d2dce6d30012e5add1d3a6b96b7470012b5add1d3a6ad6b7470266b5add1c099b96b747
noncomputable def c693trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41206331207) c693trrl c693trrr
noncomputable def c693tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48063619) c693trl c693trr
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41252482394) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16eb396e5adc05b96e5b96b5ad605ac0058000), (unpackWindows 7 3 5 0x4e93aa01334e9a00275428000), c693t⟩
theorem c693tlll_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tlll.values = true := by
  decide +kernel
theorem c693tllr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tllr.values = true := by
  decide +kernel
theorem c693tll_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1322092248248) c693tlll c693tllr (by decide +kernel) c693tlll_closed c693tllr_closed
theorem c693tlrl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tlrl.values = true := by
  decide +kernel
theorem c693tlrr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tlrr.values = true := by
  decide +kernel
theorem c693tlr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1256036585) c693tlrl c693tlrr (by decide +kernel) c693tlrl_closed c693tlrr_closed
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c693tll c693tlr (by decide +kernel) c693tll_closed c693tlr_closed
theorem c693trll_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trll.values = true := by
  decide +kernel
theorem c693trlr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trlr.values = true := by
  decide +kernel
theorem c693trl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1320884286950) c693trll c693trlr (by decide +kernel) c693trll_closed c693trlr_closed
theorem c693trrl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trrl.values = true := by
  decide +kernel
theorem c693trrr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trrr.values = true := by
  decide +kernel
theorem c693trr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41206331207) c693trrl c693trrr (by decide +kernel) c693trrl_closed c693trrr_closed
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48063619) c693trl c693trr (by decide +kernel) c693trl_closed c693trr_closed
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 2) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41252482394) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 12412965457
noncomputable def c694tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x274b5bb36009d396ecd84cf4e5bb2e133d016ecb84cf4b5bb2e009d016ecd80274e5af2e009d016bcb80274b5af2e009d0000aac00000000602a5300001800274002f2e009d2dcbcb8
noncomputable def c694tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1205bb568004ad6ed5a0266b73b4c8002800058ea9620001638004800bd3a0266b7663a4004b9798e90012b7663a400481798e90000000ca0755280038990012b5e63a75528000302
noncomputable def c694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1351438303873) c694tll c694tlr
noncomputable def c694trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5b920c0002dd64830262e5b9798098ad6e5e64ce2b5b9799338b96e5e6026205b9798098b96b5e60262b72d798098816b5e60012b75b568098800b5e60262b5ad799338816e5e6
noncomputable def c694trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x274b73995c004b9cc9eb0266b72dd1c004b96b7470012b72dd1c004b96eb4f001205add1c0002dd6b27d54a002dd1c0002d6eb270000002dc5d3aa816e7170000e5bac9c004ad6b747
noncomputable def c694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61695107) c694trl c694trr
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1268182362) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb7596e7396e5adc05b96e5b96b5ad605ac0058000), (unpackWindows 6 3 5 0x9d2755026600275528000), c694t⟩
theorem c694tll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tll.values = true := by
  decide +kernel
theorem c694tlr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlr.values = true := by
  decide +kernel
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1351438303873) c694tll c694tlr (by decide +kernel) c694tll_closed c694tlr_closed
theorem c694trl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trl.values = true := by
  decide +kernel
theorem c694trr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trr.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61695107) c694trl c694trr (by decide +kernel) c694trl_closed c694trr_closed
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1268182362) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 12413133217
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33cf330ccf333fccccc2f30b0f100c00f1c034c3e
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 12413173217
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc0cf3308c3e3cfb00dcc3433000c0c3003c40cd
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 12413253217
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc703dc3f4ff000c0cf00fc00f1
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c333033ccfe3308fc230f8ffe
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 12414565337
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c8c3e0ccfc0c00c000c30300f1
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 12414565377
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f833303c4030f030cf2
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 12414565537
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c333033ccfe33c8ff230f8ffe
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 12414565577
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cffe30f8cfe0ccc0f133cbcfc00c3c3cfff0ff2
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 12414733217
noncomputable def c702tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd6ea72aae407b812aab9bd6e04aaae407ba9caab90000000ca0407b800082500000000600f780000180ade00000602f5b8000825
noncomputable def c702tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b7aa54ebaa3dea0026eaab7a8009baa3dea953aeaab76800048ebd6e000db04002800048e3dda00012380038009baa
noncomputable def c702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33151792833) c702tll c702tlr
noncomputable def c702trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd6e00254dc000254e91f0000e53a47c07b8009537000004a8e0c00029d2383adeae53aea8003a54ebca000ee53af280000009517
noncomputable def c702trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b7aa9ca75fadea04a9d7c003a9ca75f3deaa729d7c003812a75fbd6e953955c07bb94e557bd6ee53955cf7a812a75f
noncomputable def c702tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33190896983) c702trl c702trr
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063735585706) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ca7254e539404a80048000), (unpackWindows 6 3 5 0x2f5b80f7adea7bd40038000), c702t⟩
theorem c702tll_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tll.values = true := by
  decide +kernel
theorem c702tlr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tlr.values = true := by
  decide +kernel
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33151792833) c702tll c702tlr (by decide +kernel) c702tll_closed c702tlr_closed
theorem c702trl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702trl.values = true := by
  decide +kernel
theorem c702trr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702trr.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33190896983) c702trl c702trr (by decide +kernel) c702trl_closed c702trr_closed
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 2) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063735585706) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 12732965257
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xcf0c0f80333003c4003000c300cc2
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 2) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 12733133217
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c333033ccfe30f8f3e3ff830d0fc400d0fc00300cc00f003c40c2
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 12734733217
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d03c8cf13fc4c0dc3c33f000c3030ccc00f1
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3330c3c0cff3fbffef0f8f3efcf8033
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 14141989257
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f800ff000083002cc00800f1000340031000c0300c300c4c00d
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 2) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 14142069257
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303e003fc0cc2cc00830c20f30800f1300f4c031000c0300c00cc4033d
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 2) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 14526085257
noncomputable def c708t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc03e0c0f830c3300c400f1000c0300c00c333002
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c708t⟩
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 2) c708t.values = true := by
  decide +kernel
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 14654085257
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302000b002300b33103c4f0c00c0c0cc0c70f1
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff030f0c3330c33eccfb03e330803e30f8f3e
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 15294085257
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf02cfc080c020000b3002cf008cc3133cc43c0c000c0300c300c400f1
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc00ff00ff830f30f3cccc3e0f0f8c03e03f0b3fc20c0f8cf3e
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 2) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 14655045257
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc3ef00c0ff03c70f100c0c0cc0c4c32
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 14143389257
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c703103c43f133300ccc3330f000c00f03033ccc
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff03ff0ffcffcc3e33f8032003700d30cbcfe
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 14143429257
noncomputable def c713tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc333303c0c00330c0cc033c03cf0000c000f00c3c0300c
noncomputable def c713tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3034000dc0034c00d33cc400f133f30c031330c403f1
noncomputable def c713tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c713tll c713tlr
noncomputable def c713trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc320f0c8c0320c0cb303200f3703cd330370f0d33c340032
noncomputable def c713trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc30fe0f3f800ffccfc8303e03cc8cf32cfcc83c3e
noncomputable def c713tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c713trl c713trr
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199693) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c713t⟩
theorem c713tll_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tll.values = true := by
  decide +kernel
theorem c713tlr_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tlr.values = true := by
  decide +kernel
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c713tll c713tlr (by decide +kernel) c713tll_closed c713tlr_closed
theorem c713trl_closed : every (GhostNGram.checkLocal c713M c713S 2) c713trl.values = true := by
  decide +kernel
theorem c713trr_closed : every (GhostNGram.checkLocal c713M c713S 2) c713trr.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c713trl c713trr (by decide +kernel) c713trl_closed c713trr_closed
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 2) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199693) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 14143509257
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003d303f400f10ff30c03103fc4c0cc0cf300ff0000c033f00c0300fcc
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff03ffc33fe0ffc8303e0fff8c0f20cfc8cffd30ff40ffdcc0c80ff2
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 2) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part182
