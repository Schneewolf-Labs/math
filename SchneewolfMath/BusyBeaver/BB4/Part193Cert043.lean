import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c4582M : Machine 4 := unpackMachine4 1336191497
noncomputable def c4582tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xeda0eeb6dc000ebbcdaf0eda00036dca368000db70003800369400000000600ed40000180a35000006000038ef36bc
noncomputable def c4582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ef37c101da000ee85b468003ba100003bcdf040000eeb81d3b68bbadb728da2eeb6dc0000000ca040002eeb81d
noncomputable def c4582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2807313643228) c4582tll c4582tlr
noncomputable def c4582trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xeda00775b6002001de6b80085d779ae000e01dd6d800000653826d1a3baef44076aeebbd16d1abbaef440005e6f382
noncomputable def c4582trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76dd77a4f6d1a01de8bdb46dd77a2f01da01de93c076800040f000f75dd6d8eda5d775b6a36975dd6d9b46800040f
noncomputable def c4582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2807298487734) c4582trl c4582trr
noncomputable def c4582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31825247185) c4582tl c4582tr
noncomputable def c4582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbaee01dd7798ef35dd63bac0018000), (unpackWindows 6 3 5 0x28da1db46d1a03b40038000), c4582t⟩
theorem c4582tll_closed : every (GhostNGram.checkLocal c4582M c4582S 2) c4582tll.values = true := by
  decide +kernel
theorem c4582tlr_closed : every (GhostNGram.checkLocal c4582M c4582S 2) c4582tlr.values = true := by
  decide +kernel
theorem c4582tl_closed : every (GhostNGram.checkLocal c4582M c4582S 2) c4582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2807313643228) c4582tll c4582tlr (by decide +kernel) c4582tll_closed c4582tlr_closed
theorem c4582trl_closed : every (GhostNGram.checkLocal c4582M c4582S 2) c4582trl.values = true := by
  decide +kernel
theorem c4582trr_closed : every (GhostNGram.checkLocal c4582M c4582S 2) c4582trr.values = true := by
  decide +kernel
theorem c4582tr_closed : every (GhostNGram.checkLocal c4582M c4582S 2) c4582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2807298487734) c4582trl c4582trr (by decide +kernel) c4582trl_closed c4582trr_closed
theorem c4582t_closed : every (GhostNGram.checkLocal c4582M c4582S 2) c4582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31825247185) c4582tl c4582tr (by decide +kernel) c4582tl_closed c4582tr_closed
noncomputable def c4582 : VerifiedNonhalting4 := ⟨c4582M,
  GhostNGram.check_neverHalts c4582M c4582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4582t_closed)⟩
noncomputable def c4583M : Machine 4 := unpackMachine4 1336199497
noncomputable def c4583tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4243aadb50007aeab6d4001e3aadb51ed90eab6d493643aadb51ed900036d49364000db524d4000018000000000600ed40000180000e000da5010900036d4
noncomputable def c4583tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x849a3aaeb240080eabac90000baae0f40f68eabac96c9a3aaeb240768003aa16c9a000ea8400000032819364baadb501092eab6d400003aae0761268003aa1
noncomputable def c4583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119883732692) c4583tll c4583tlr
noncomputable def c4583trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x936555d56d810955755b6042401d56d8007d5755b67b6555d56d800380755b67b6401d56d80082eabac96c9abaaeb26126aeabac900000194e0a4d900755b6
noncomputable def c4583trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2126d57592f002155d64bc008007592f03db55d64bdb26d57592f03da01d64bdb26807592f01da000103db26800040f849a000103e126807592f
noncomputable def c4583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89610178) c4583trl c4583trr
noncomputable def c4583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66218277577) c4583tl c4583tr
noncomputable def c4583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2aba80755d563aac0018000), (unpackWindows 11 3 5 0x84a4d93db20020003e126b64d03da03b40038000), c4583t⟩
theorem c4583tll_closed : every (GhostNGram.checkLocal c4583M c4583S 2) c4583tll.values = true := by
  decide +kernel
theorem c4583tlr_closed : every (GhostNGram.checkLocal c4583M c4583S 2) c4583tlr.values = true := by
  decide +kernel
theorem c4583tl_closed : every (GhostNGram.checkLocal c4583M c4583S 2) c4583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119883732692) c4583tll c4583tlr (by decide +kernel) c4583tll_closed c4583tlr_closed
theorem c4583trl_closed : every (GhostNGram.checkLocal c4583M c4583S 2) c4583trl.values = true := by
  decide +kernel
theorem c4583trr_closed : every (GhostNGram.checkLocal c4583M c4583S 2) c4583trr.values = true := by
  decide +kernel
theorem c4583tr_closed : every (GhostNGram.checkLocal c4583M c4583S 2) c4583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89610178) c4583trl c4583trr (by decide +kernel) c4583trl_closed c4583trr_closed
theorem c4583t_closed : every (GhostNGram.checkLocal c4583M c4583S 2) c4583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66218277577) c4583tl c4583tr (by decide +kernel) c4583tl_closed c4583tr_closed
noncomputable def c4583 : VerifiedNonhalting4 := ⟨c4583M,
  GhostNGram.check_neverHalts c4583M c4583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4583t_closed)⟩
noncomputable def c4584M : Machine 4 := unpackMachine4 1336215497
noncomputable def c4584tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c430fc0f3f3c3f0000c3c03003cc3cff0
noncomputable def c4584tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc3c3ffe3c03c03f2033c4fff103f3433fe
noncomputable def c4584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c4584tl c4584tr
noncomputable def c4584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c4584t⟩
theorem c4584tl_closed : every (GhostNGram.checkLocal c4584M c4584S 2) c4584tl.values = true := by
  decide +kernel
theorem c4584tr_closed : every (GhostNGram.checkLocal c4584M c4584S 2) c4584tr.values = true := by
  decide +kernel
theorem c4584t_closed : every (GhostNGram.checkLocal c4584M c4584S 2) c4584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c4584tl c4584tr (by decide +kernel) c4584tl_closed c4584tr_closed
noncomputable def c4584 : VerifiedNonhalting4 := ⟨c4584M,
  GhostNGram.check_neverHalts c4584M c4584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4584t_closed)⟩
noncomputable def c4585M : Machine 4 := unpackMachine4 1336231497
noncomputable def c4585t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff8f00f03f340f3200fc830fc003c433f0000c3c0300ffc0f0f1
noncomputable def c4585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4585t⟩
theorem c4585t_closed : every (GhostNGram.checkLocal c4585M c4585S 2) c4585t.values = true := by
  decide +kernel
noncomputable def c4585 : VerifiedNonhalting4 := ⟨c4585M,
  GhostNGram.check_neverHalts c4585M c4585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4585t_closed)⟩
noncomputable def c4586M : Machine 4 := unpackMachine4 1336263497
noncomputable def c4586tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff4f3fdfc0f4f0fdfc3f400f13c3c430fc000c3c030fc0c7f0f1
noncomputable def c4586tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fe3c03ff0fe0cff8f3feffff403f203ff43ffd3fff4f0fe
noncomputable def c4586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c4586tl c4586tr
noncomputable def c4586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4586t⟩
theorem c4586tl_closed : every (GhostNGram.checkLocal c4586M c4586S 2) c4586tl.values = true := by
  decide +kernel
theorem c4586tr_closed : every (GhostNGram.checkLocal c4586M c4586S 2) c4586tr.values = true := by
  decide +kernel
theorem c4586t_closed : every (GhostNGram.checkLocal c4586M c4586S 2) c4586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c4586tl c4586tr (by decide +kernel) c4586tl_closed c4586tr_closed
noncomputable def c4586 : VerifiedNonhalting4 := ⟨c4586M,
  GhostNGram.check_neverHalts c4586M c4586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4586t_closed)⟩
noncomputable def c4587M : Machine 4 := unpackMachine4 1336271497
noncomputable def c4587t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00f03ff403f20cff800f1000c3c0300c3f0f0f1
noncomputable def c4587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4587t⟩
theorem c4587t_closed : every (GhostNGram.checkLocal c4587M c4587S 2) c4587t.values = true := by
  decide +kernel
noncomputable def c4587 : VerifiedNonhalting4 := ⟨c4587M,
  GhostNGram.check_neverHalts c4587M c4587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4587t_closed)⟩
noncomputable def c4588M : Machine 4 := unpackMachine4 1336279497
noncomputable def c4588tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b64baadb524d92eab6d43b643aadb524d90eab6d404643aadb50003aeaf6949364000db524d4000018000000000600ed40000180000e000da5011900036d4
noncomputable def c4588tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23268eabac900223aaeb263268003aa101da3aaeb25b268eabac90000baae2740768003aa10000000ca040002eaf28100003aae275b268003aa1
noncomputable def c4588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75479299796) c4588tll c4588tlr
noncomputable def c4588trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b6555d56da4d955755b6936401d56d811900755b6000f55d56d800055e5382000e01d56d8008aeabac96c9abaaeb26326aeabac900000194e08ed900755b6
noncomputable def c4588trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8d57592f01db55d64fc008807592f6c9b55d64be326d57592f8c9a000103db26807592f000155d5f18076800040f6c9a000103e326807592f
noncomputable def c4588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75519972790) c4588trl c4588trr
noncomputable def c4588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31858539209) c4588tl c4588tr
noncomputable def c4588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x155d403aaeaf5d563aac0018000), (unpackWindows 9 3 5 0x232936476c8008c64d6c9a03b40038000), c4588t⟩
theorem c4588tll_closed : every (GhostNGram.checkLocal c4588M c4588S 2) c4588tll.values = true := by
  decide +kernel
theorem c4588tlr_closed : every (GhostNGram.checkLocal c4588M c4588S 2) c4588tlr.values = true := by
  decide +kernel
theorem c4588tl_closed : every (GhostNGram.checkLocal c4588M c4588S 2) c4588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75479299796) c4588tll c4588tlr (by decide +kernel) c4588tll_closed c4588tlr_closed
theorem c4588trl_closed : every (GhostNGram.checkLocal c4588M c4588S 2) c4588trl.values = true := by
  decide +kernel
theorem c4588trr_closed : every (GhostNGram.checkLocal c4588M c4588S 2) c4588trr.values = true := by
  decide +kernel
theorem c4588tr_closed : every (GhostNGram.checkLocal c4588M c4588S 2) c4588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75519972790) c4588trl c4588trr (by decide +kernel) c4588trl_closed c4588trr_closed
theorem c4588t_closed : every (GhostNGram.checkLocal c4588M c4588S 2) c4588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31858539209) c4588tl c4588tr (by decide +kernel) c4588tl_closed c4588tr_closed
noncomputable def c4588 : VerifiedNonhalting4 := ⟨c4588M,
  GhostNGram.check_neverHalts c4588M c4588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4588t_closed)⟩
noncomputable def c4589M : Machine 4 := unpackMachine4 1336295497
noncomputable def c4589tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10f900036d493643aadb50ed40eab7c43b50baadf124d900036d4000155c4600003800369400000000600ed4000018093500000600003ae23694
noncomputable def c4589tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x76aeabaa16c9a3aaeb240768003aa16c9a000ea85f268003aa10000b88ca040000eab89d9364baadb510f92eab6d40000000ca040002eab89d
noncomputable def c4589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1166367438548) c4589tll c4589tlr
noncomputable def c4589trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3d5755b6936555d56d800380755b6936401d56d90f900755b66a1ebaaeb2400000653826a1e3aaeb25b26aeabac97c9abaaeb240004465382
noncomputable def c4589trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f26d57592f6a1f55d64bdf26807592f6a1e01d64bdb26d57592f7c9a000103c076d57140f3b5155d56f8076800040f6c9a000103db26807592f
noncomputable def c4589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1166441665974) c4589trl c4589trr
noncomputable def c4589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2140653927113) c4589tl c4589tr
noncomputable def c4589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xaaea01d6ab8aeab1d56b88c0018000), (unpackWindows 9 3 5 0x21f29364d43df26b64d01da76a00038000), c4589t⟩
theorem c4589tll_closed : every (GhostNGram.checkLocal c4589M c4589S 2) c4589tll.values = true := by
  decide +kernel
theorem c4589tlr_closed : every (GhostNGram.checkLocal c4589M c4589S 2) c4589tlr.values = true := by
  decide +kernel
theorem c4589tl_closed : every (GhostNGram.checkLocal c4589M c4589S 2) c4589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1166367438548) c4589tll c4589tlr (by decide +kernel) c4589tll_closed c4589tlr_closed
theorem c4589trl_closed : every (GhostNGram.checkLocal c4589M c4589S 2) c4589trl.values = true := by
  decide +kernel
theorem c4589trr_closed : every (GhostNGram.checkLocal c4589M c4589S 2) c4589trr.values = true := by
  decide +kernel
theorem c4589tr_closed : every (GhostNGram.checkLocal c4589M c4589S 2) c4589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1166441665974) c4589trl c4589trr (by decide +kernel) c4589trl_closed c4589trr_closed
theorem c4589t_closed : every (GhostNGram.checkLocal c4589M c4589S 2) c4589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2140653927113) c4589tl c4589tr (by decide +kernel) c4589tl_closed c4589tr_closed
noncomputable def c4589 : VerifiedNonhalting4 := ⟨c4589M,
  GhostNGram.check_neverHalts c4589M c4589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4589t_closed)⟩
noncomputable def c4590M : Machine 4 := unpackMachine4 1336311497
noncomputable def c4590tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3be43aadb524d900036d43be4000db524d90eab6d4000e000da500038eab7c400000000600ed4000018093500000600003aeab7c4
noncomputable def c4590tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f268eabac96c9a000ea85f268003aa16c9a3aaeb240002eab89d3be4baadb50000000328100003aae2740768003aa1
noncomputable def c4590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2532200593108) c4590tll c4590tlr
noncomputable def c4590trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3be555d56da4d900755b63be401d56da4d955755b600000194e0800055713826c9abaaeb25f26aeabac901debaaeb2400380755b6
noncomputable def c4590trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77d57592f01de01d64bdb26d57592f7c9b55d64bdb26807592f01da000103db26800040f7c9a000103df26807592f
noncomputable def c4590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029133758) c4590trl c4590trr
noncomputable def c4590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32093420233) c4590tl c4590tr
noncomputable def c4590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2aba80755d563aac0018000), (unpackWindows 8 3 5 0x3be526c8077be4d6c9a03b40038000), c4590t⟩
theorem c4590tll_closed : every (GhostNGram.checkLocal c4590M c4590S 2) c4590tll.values = true := by
  decide +kernel
theorem c4590tlr_closed : every (GhostNGram.checkLocal c4590M c4590S 2) c4590tlr.values = true := by
  decide +kernel
theorem c4590tl_closed : every (GhostNGram.checkLocal c4590M c4590S 2) c4590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2532200593108) c4590tll c4590tlr (by decide +kernel) c4590tll_closed c4590tlr_closed
theorem c4590trl_closed : every (GhostNGram.checkLocal c4590M c4590S 2) c4590trl.values = true := by
  decide +kernel
theorem c4590trr_closed : every (GhostNGram.checkLocal c4590M c4590S 2) c4590trr.values = true := by
  decide +kernel
theorem c4590tr_closed : every (GhostNGram.checkLocal c4590M c4590S 2) c4590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029133758) c4590trl c4590trr (by decide +kernel) c4590trl_closed c4590trr_closed
theorem c4590t_closed : every (GhostNGram.checkLocal c4590M c4590S 2) c4590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32093420233) c4590tl c4590tr (by decide +kernel) c4590tl_closed c4590tr_closed
noncomputable def c4590 : VerifiedNonhalting4 := ⟨c4590M,
  GhostNGram.check_neverHalts c4590M c4590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4590t_closed)⟩
noncomputable def c4591M : Machine 4 := unpackMachine4 1467367497
noncomputable def c4591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c8cf1f3c40f1fff3031c3c73fc33f3cfcf0f0030c0c303cc3f0ffc
noncomputable def c4591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ff00cc0f333fffecff8ffeffc83f2cfc8ff20ff8c03
noncomputable def c4591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4591tl c4591tr
noncomputable def c4591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4591t⟩
theorem c4591tl_closed : every (GhostNGram.checkLocal c4591M c4591S 1) c4591tl.values = true := by
  decide +kernel
theorem c4591tr_closed : every (GhostNGram.checkLocal c4591M c4591S 1) c4591tr.values = true := by
  decide +kernel
theorem c4591t_closed : every (GhostNGram.checkLocal c4591M c4591S 1) c4591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4591tl c4591tr (by decide +kernel) c4591tl_closed c4591tr_closed
noncomputable def c4591 : VerifiedNonhalting4 := ⟨c4591M,
  GhostNGram.check_neverHalts c4591M c4591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4591t_closed)⟩
noncomputable def c4592M : Machine 4 := unpackMachine4 2107367497
noncomputable def c4592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233c7cf103c7ffcf0c70f1cff0cfcf3f303c00c3030c3f0ffc
noncomputable def c4592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc33303cccf3ff83fecff8cfe3fcbff2f3fbffe
noncomputable def c4592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4592tl c4592tr
noncomputable def c4592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4592t⟩
theorem c4592tl_closed : every (GhostNGram.checkLocal c4592M c4592S 1) c4592tl.values = true := by
  decide +kernel
theorem c4592tr_closed : every (GhostNGram.checkLocal c4592M c4592S 1) c4592tr.values = true := by
  decide +kernel
theorem c4592t_closed : every (GhostNGram.checkLocal c4592M c4592S 1) c4592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4592tl c4592tr (by decide +kernel) c4592tl_closed c4592tr_closed
noncomputable def c4592 : VerifiedNonhalting4 := ⟨c4592M,
  GhostNGram.check_neverHalts c4592M c4592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4592t_closed)⟩
noncomputable def c4593M : Machine 4 := unpackMachine4 1470567497
noncomputable def c4593tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff330fc00ff303fc3c0f3f03c000c3c030300f030fc
noncomputable def c4593tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c830f2cc3c8f0f2c03c4f0f1300c7c031003c7f0f1
noncomputable def c4593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246780) c4593tll c4593tlr
noncomputable def c4593trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03ff3fecc00ff0030cffb33fec0fc8c3f2f0fc8f3fe
noncomputable def c4593trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3ccfcfcc33c0fcfc3f3fcfcf
noncomputable def c4593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12495) c4593trl c4593trr
noncomputable def c4593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c4593tl c4593tr
noncomputable def c4593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4593t⟩
theorem c4593tll_closed : every (GhostNGram.checkLocal c4593M c4593S 2) c4593tll.values = true := by
  decide +kernel
theorem c4593tlr_closed : every (GhostNGram.checkLocal c4593M c4593S 2) c4593tlr.values = true := by
  decide +kernel
theorem c4593tl_closed : every (GhostNGram.checkLocal c4593M c4593S 2) c4593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246780) c4593tll c4593tlr (by decide +kernel) c4593tll_closed c4593tlr_closed
theorem c4593trl_closed : every (GhostNGram.checkLocal c4593M c4593S 2) c4593trl.values = true := by
  decide +kernel
theorem c4593trr_closed : every (GhostNGram.checkLocal c4593M c4593S 2) c4593trr.values = true := by
  decide +kernel
theorem c4593tr_closed : every (GhostNGram.checkLocal c4593M c4593S 2) c4593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12495) c4593trl c4593trr (by decide +kernel) c4593trl_closed c4593trr_closed
theorem c4593t_closed : every (GhostNGram.checkLocal c4593M c4593S 2) c4593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c4593tl c4593tr (by decide +kernel) c4593tl_closed c4593tr_closed
noncomputable def c4593 : VerifiedNonhalting4 := ⟨c4593M,
  GhostNGram.check_neverHalts c4593M c4593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4593t_closed)⟩
noncomputable def c4594M : Machine 4 := unpackMachine4 1726567497
noncomputable def c4594t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf03f3f300300fc833fe3c03c03fc003c4c03c000c3c0300c3f0f0f1
noncomputable def c4594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3300), c4594t⟩
theorem c4594t_closed : every (GhostNGram.checkLocal c4594M c4594S 2) c4594t.values = true := by
  decide +kernel
noncomputable def c4594 : VerifiedNonhalting4 := ⟨c4594M,
  GhostNGram.check_neverHalts c4594M c4594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4594t_closed)⟩
noncomputable def c4595M : Machine 4 := unpackMachine4 2366567497
noncomputable def c4595tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3281b3f5d8fdf934fd763f7e4d3f401f731000b007dcc4b3f401f731000b763f7e4b6680025eb359a000058c000e000e6528fd000018000000000600f360000180b668000163359a00097ac
noncomputable def c4595tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1fa78fb1d7f7eb2000e9dc1678fb1d7f7eb23ec7f4f3478000d2705b23ec7f4c16c8003a7701e6000183c003807d8cecd16000120ed9a007d8becd1e000fba40000065382d66801f62f80000fb1b1f
noncomputable def c4595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32614923953) c4595tl c4595tr
noncomputable def c4595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xfa3ec40018000), (unpackWindows 13 3 5 0x69fab3f4fd6416c8016d6696cd0079bf4f059f9a3c0038000), c4595t⟩
theorem c4595tl_closed : every (GhostNGram.checkLocal c4595M c4595S 2) c4595tl.values = true := by
  decide +kernel
theorem c4595tr_closed : every (GhostNGram.checkLocal c4595M c4595S 2) c4595tr.values = true := by
  decide +kernel
theorem c4595t_closed : every (GhostNGram.checkLocal c4595M c4595S 2) c4595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32614923953) c4595tl c4595tr (by decide +kernel) c4595tl_closed c4595tr_closed
noncomputable def c4595 : VerifiedNonhalting4 := ⟨c4595M,
  GhostNGram.check_neverHalts c4595M c4595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4595t_closed)⟩
noncomputable def c4596M : Machine 4 := unpackMachine4 2628967497
noncomputable def c4596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1c0c40f1c3c70fc33f3c3c00c303003f3cfc
noncomputable def c4596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f3f3bfcef00fff20f3b3f2f3c83f23fcb3ce
noncomputable def c4596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4596tl c4596tr
noncomputable def c4596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4596t⟩
theorem c4596tl_closed : every (GhostNGram.checkLocal c4596M c4596S 1) c4596tl.values = true := by
  decide +kernel
theorem c4596tr_closed : every (GhostNGram.checkLocal c4596M c4596S 1) c4596tr.values = true := by
  decide +kernel
theorem c4596t_closed : every (GhostNGram.checkLocal c4596M c4596S 1) c4596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4596tl c4596tr (by decide +kernel) c4596tl_closed c4596tr_closed
noncomputable def c4596 : VerifiedNonhalting4 := ⟨c4596M,
  GhostNGram.check_neverHalts c4596M c4596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4596t_closed)⟩
noncomputable def c4597M : Machine 4 := unpackMachine4 2644967497
noncomputable def c4597tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0cf3cf3cf3f03c000c3c0303c0f00f3c
noncomputable def c4597tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c031f00c7c0fc3fcf3ff3c303f030fc
noncomputable def c4597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212796) c4597tll c4597tlr
noncomputable def c4597trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3803f20cf38f0f2fc3c430f2cc3cbf0f2
noncomputable def c4597trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03ff3c3cc03f33c3fcf3bf0030cf0cf3c3
noncomputable def c4597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c4597trl c4597trr
noncomputable def c4597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c4597tl c4597tr
noncomputable def c4597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4597t⟩
theorem c4597tll_closed : every (GhostNGram.checkLocal c4597M c4597S 2) c4597tll.values = true := by
  decide +kernel
theorem c4597tlr_closed : every (GhostNGram.checkLocal c4597M c4597S 2) c4597tlr.values = true := by
  decide +kernel
theorem c4597tl_closed : every (GhostNGram.checkLocal c4597M c4597S 2) c4597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212796) c4597tll c4597tlr (by decide +kernel) c4597tll_closed c4597tlr_closed
theorem c4597trl_closed : every (GhostNGram.checkLocal c4597M c4597S 2) c4597trl.values = true := by
  decide +kernel
theorem c4597trr_closed : every (GhostNGram.checkLocal c4597M c4597S 2) c4597trr.values = true := by
  decide +kernel
theorem c4597tr_closed : every (GhostNGram.checkLocal c4597M c4597S 2) c4597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c4597trl c4597trr (by decide +kernel) c4597trl_closed c4597trr_closed
theorem c4597t_closed : every (GhostNGram.checkLocal c4597M c4597S 2) c4597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c4597tl c4597tr (by decide +kernel) c4597tl_closed c4597tr_closed
noncomputable def c4597 : VerifiedNonhalting4 := ⟨c4597M,
  GhostNGram.check_neverHalts c4597M c4597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4597t_closed)⟩
noncomputable def c4598M : Machine 4 := unpackMachine4 2660967497
noncomputable def c4598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c703103c4cfc00c3030f0f3cfc
noncomputable def c4598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fffef00c3fe33cbcf20fc8ffe
noncomputable def c4598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c4598tl c4598tr
noncomputable def c4598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4598t⟩
theorem c4598tl_closed : every (GhostNGram.checkLocal c4598M c4598S 1) c4598tl.values = true := by
  decide +kernel
theorem c4598tr_closed : every (GhostNGram.checkLocal c4598M c4598S 1) c4598tr.values = true := by
  decide +kernel
theorem c4598t_closed : every (GhostNGram.checkLocal c4598M c4598S 1) c4598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c4598tl c4598tr (by decide +kernel) c4598tl_closed c4598tr_closed
noncomputable def c4598 : VerifiedNonhalting4 := ⟨c4598M,
  GhostNGram.check_neverHalts c4598M c4598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4598t_closed)⟩
noncomputable def c4599M : Machine 4 := unpackMachine4 2689767497
noncomputable def c4599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcf20fcbc03c0c40f100c3c3c33f0cf2
noncomputable def c4599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4599t⟩
theorem c4599t_closed : every (GhostNGram.checkLocal c4599M c4599S 1) c4599t.values = true := by
  decide +kernel
noncomputable def c4599 : VerifiedNonhalting4 := ⟨c4599M,
  GhostNGram.check_neverHalts c4599M c4599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4599t_closed)⟩
noncomputable def c4600M : Machine 4 := unpackMachine4 2753775497
noncomputable def c4600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33703103c70f1f0f0cfc00c0c3000f3cfc
noncomputable def c4600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fff2300fc030fcb3f2c0c8cf2f3c8ff2
noncomputable def c4600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4600tl c4600tr
noncomputable def c4600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4600t⟩
theorem c4600tl_closed : every (GhostNGram.checkLocal c4600M c4600S 1) c4600tl.values = true := by
  decide +kernel
theorem c4600tr_closed : every (GhostNGram.checkLocal c4600M c4600S 1) c4600tr.values = true := by
  decide +kernel
theorem c4600t_closed : every (GhostNGram.checkLocal c4600M c4600S 1) c4600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4600tl c4600tr (by decide +kernel) c4600tl_closed c4600tr_closed
noncomputable def c4600 : VerifiedNonhalting4 := ⟨c4600M,
  GhostNGram.check_neverHalts c4600M c4600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4600t_closed)⟩
noncomputable def c4601M : Machine 4 := unpackMachine4 2753783497
noncomputable def c4601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x340cdc0c40f1c3c4cfcf3f0c3c00c0c30f0f0031
noncomputable def c4601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03f3f23fcbff233cbcf2c0c80f2c3c83f2
noncomputable def c4601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4601tl c4601tr
noncomputable def c4601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4601t⟩
theorem c4601tl_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601tl.values = true := by
  decide +kernel
theorem c4601tr_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601tr.values = true := by
  decide +kernel
theorem c4601t_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4601tl c4601tr (by decide +kernel) c4601tl_closed c4601tr_closed
noncomputable def c4601 : VerifiedNonhalting4 := ⟨c4601M,
  GhostNGram.check_neverHalts c4601M c4601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4601t_closed)⟩
noncomputable def c4602M : Machine 4 := unpackMachine4 2753799497
noncomputable def c4602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc0c40f1c3c4cfcf3f0c3c00c0c30f0f0031
noncomputable def c4602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff03cff2ffcbc03f3c83f203cb0f233cb3f2
noncomputable def c4602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4602tl c4602tr
noncomputable def c4602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4602t⟩
theorem c4602tl_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602tl.values = true := by
  decide +kernel
theorem c4602tr_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602tr.values = true := by
  decide +kernel
theorem c4602t_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4602tl c4602tr (by decide +kernel) c4602tl_closed c4602tr_closed
noncomputable def c4602 : VerifiedNonhalting4 := ⟨c4602M,
  GhostNGram.check_neverHalts c4602M c4602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4602t_closed)⟩
noncomputable def c4603M : Machine 4 := unpackMachine4 2753839497
noncomputable def c4603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303203c80cd03c70f1c334cfcf3f0c3c00c0c30f0f3031
noncomputable def c4603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fc0f0c0f3033c0cff2ffc83f233cbcf2cfcbc03
noncomputable def c4603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4603tl c4603tr
noncomputable def c4603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4603t⟩
theorem c4603tl_closed : every (GhostNGram.checkLocal c4603M c4603S 1) c4603tl.values = true := by
  decide +kernel
theorem c4603tr_closed : every (GhostNGram.checkLocal c4603M c4603S 1) c4603tr.values = true := by
  decide +kernel
theorem c4603t_closed : every (GhostNGram.checkLocal c4603M c4603S 1) c4603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4603tl c4603tr (by decide +kernel) c4603tl_closed c4603tr_closed
noncomputable def c4603 : VerifiedNonhalting4 := ⟨c4603M,
  GhostNGram.check_neverHalts c4603M c4603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4603t_closed)⟩
noncomputable def c4604M : Machine 4 := unpackMachine4 2753855497
noncomputable def c4604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f703103c70f1f0f0cfc00c0c3030f3cfc
noncomputable def c4604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcbff2f00c3f2c0c8cf2f3cb3f2
noncomputable def c4604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4604tl c4604tr
noncomputable def c4604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4604t⟩
theorem c4604tl_closed : every (GhostNGram.checkLocal c4604M c4604S 1) c4604tl.values = true := by
  decide +kernel
theorem c4604tr_closed : every (GhostNGram.checkLocal c4604M c4604S 1) c4604tr.values = true := by
  decide +kernel
theorem c4604t_closed : every (GhostNGram.checkLocal c4604M c4604S 1) c4604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4604tl c4604tr (by decide +kernel) c4604tl_closed c4604tr_closed
noncomputable def c4604 : VerifiedNonhalting4 := ⟨c4604M,
  GhostNGram.check_neverHalts c4604M c4604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4604t_closed)⟩
noncomputable def c4605M : Machine 4 := unpackMachine4 2753879497
noncomputable def c4605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fd33f3cfc00c0c30f0f3031
noncomputable def c4605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffcbc03303f3f233cbcf20fc8ff2
noncomputable def c4605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4605tl c4605tr
noncomputable def c4605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4605t⟩
theorem c4605tl_closed : every (GhostNGram.checkLocal c4605M c4605S 1) c4605tl.values = true := by
  decide +kernel
theorem c4605tr_closed : every (GhostNGram.checkLocal c4605M c4605S 1) c4605tr.values = true := by
  decide +kernel
theorem c4605t_closed : every (GhostNGram.checkLocal c4605M c4605S 1) c4605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4605tl c4605tr (by decide +kernel) c4605tl_closed c4605tr_closed
noncomputable def c4605 : VerifiedNonhalting4 := ⟨c4605M,
  GhostNGram.check_neverHalts c4605M c4605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4605t_closed)⟩
noncomputable def c4606M : Machine 4 := unpackMachine4 2753895497
noncomputable def c4606tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc3f03c03fc03ff03ffc033f03cfc0f0f0000c33030fc3c3f3f0
noncomputable def c4606tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fdf03f400f103fc7c03d3fff3fffc0cff00ffc0fff3c031
noncomputable def c4606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c4606tll c4606tlr
noncomputable def c4606trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c8f0f20fff4fffdffff40ffd33ff4f3fdf0ff433fdfcff7cffd
noncomputable def c4606trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3cf3cffcf3c3fcf3c03cf0cf00fc80ff2fc00c33cf
noncomputable def c4606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c4606trl c4606trr
noncomputable def c4606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c4606tl c4606tr
noncomputable def c4606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c4606t⟩
theorem c4606tll_closed : every (GhostNGram.checkLocal c4606M c4606S 2) c4606tll.values = true := by
  decide +kernel
theorem c4606tlr_closed : every (GhostNGram.checkLocal c4606M c4606S 2) c4606tlr.values = true := by
  decide +kernel
theorem c4606tl_closed : every (GhostNGram.checkLocal c4606M c4606S 2) c4606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c4606tll c4606tlr (by decide +kernel) c4606tll_closed c4606tlr_closed
theorem c4606trl_closed : every (GhostNGram.checkLocal c4606M c4606S 2) c4606trl.values = true := by
  decide +kernel
theorem c4606trr_closed : every (GhostNGram.checkLocal c4606M c4606S 2) c4606trr.values = true := by
  decide +kernel
theorem c4606tr_closed : every (GhostNGram.checkLocal c4606M c4606S 2) c4606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c4606trl c4606trr (by decide +kernel) c4606trl_closed c4606trr_closed
theorem c4606t_closed : every (GhostNGram.checkLocal c4606M c4606S 2) c4606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c4606tl c4606tr (by decide +kernel) c4606tl_closed c4606tr_closed
noncomputable def c4606 : VerifiedNonhalting4 := ⟨c4606M,
  GhostNGram.check_neverHalts c4606M c4606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4606t_closed)⟩
noncomputable def c4607M : Machine 4 := unpackMachine4 2753911497
noncomputable def c4607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0c40f1c3c4cfc00c0c30f0f3cfc
noncomputable def c4607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcbff2f00c3f2c0c8cf2f3cb3f2
noncomputable def c4607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4607tl c4607tr
noncomputable def c4607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4607t⟩
theorem c4607tl_closed : every (GhostNGram.checkLocal c4607M c4607S 1) c4607tl.values = true := by
  decide +kernel
theorem c4607tr_closed : every (GhostNGram.checkLocal c4607M c4607S 1) c4607tr.values = true := by
  decide +kernel
theorem c4607t_closed : every (GhostNGram.checkLocal c4607M c4607S 1) c4607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4607tl c4607tr (by decide +kernel) c4607tl_closed c4607tr_closed
noncomputable def c4607 : VerifiedNonhalting4 := ⟨c4607M,
  GhostNGram.check_neverHalts c4607M c4607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4607t_closed)⟩
noncomputable def c4608M : Machine 4 := unpackMachine4 2817767497
noncomputable def c4608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f1c3c7cfc00c3c3c33f3031
noncomputable def c4608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003f00fff20fcb3f23fc8003
noncomputable def c4608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4608tl c4608tr
noncomputable def c4608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4608t⟩
theorem c4608tl_closed : every (GhostNGram.checkLocal c4608M c4608S 1) c4608tl.values = true := by
  decide +kernel
theorem c4608tr_closed : every (GhostNGram.checkLocal c4608M c4608S 1) c4608tr.values = true := by
  decide +kernel
theorem c4608t_closed : every (GhostNGram.checkLocal c4608M c4608S 1) c4608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4608tl c4608tr (by decide +kernel) c4608tl_closed c4608tr_closed
noncomputable def c4608 : VerifiedNonhalting4 := ⟨c4608M,
  GhostNGram.check_neverHalts c4608M c4608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4608t_closed)⟩
noncomputable def c4609M : Machine 4 := unpackMachine4 2945767497
noncomputable def c4609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03ccf2f3c83f233f303100c0c3cf0f00f1
noncomputable def c4609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4609t⟩
theorem c4609t_closed : every (GhostNGram.checkLocal c4609M c4609S 1) c4609t.values = true := by
  decide +kernel
noncomputable def c4609 : VerifiedNonhalting4 := ⟨c4609M,
  GhostNGram.check_neverHalts c4609M c4609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4609t_closed)⟩
noncomputable def c4610M : Machine 4 := unpackMachine4 3009815497
noncomputable def c4610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03f00fcf2f034cf20fc800dc0c40f1f0f003000f0c3c33f0c0d
noncomputable def c4610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4610t⟩
theorem c4610t_closed : every (GhostNGram.checkLocal c4610M c4610S 1) c4610t.values = true := by
  decide +kernel
noncomputable def c4610 : VerifiedNonhalting4 := ⟨c4610M,
  GhostNGram.check_neverHalts c4610M c4610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4610t_closed)⟩
noncomputable def c4611M : Machine 4 := unpackMachine4 3009823497
noncomputable def c4611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c3f2f00ccf2f0340f2f3c800dc0c40f133f003030f3c3c00c4c0d
noncomputable def c4611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4611t⟩
theorem c4611t_closed : every (GhostNGram.checkLocal c4611M c4611S 1) c4611t.values = true := by
  decide +kernel
noncomputable def c4611 : VerifiedNonhalting4 := ⟨c4611M,
  GhostNGram.check_neverHalts c4611M c4611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4611t_closed)⟩
noncomputable def c4612M : Machine 4 := unpackMachine4 3009839497
noncomputable def c4612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303703103c4cfc00c0c3cf0f0031
noncomputable def c4612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c3f203c8cf2f3cbc03
noncomputable def c4612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c4612tl c4612tr
noncomputable def c4612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4612t⟩
theorem c4612tl_closed : every (GhostNGram.checkLocal c4612M c4612S 1) c4612tl.values = true := by
  decide +kernel
theorem c4612tr_closed : every (GhostNGram.checkLocal c4612M c4612S 1) c4612tr.values = true := by
  decide +kernel
theorem c4612t_closed : every (GhostNGram.checkLocal c4612M c4612S 1) c4612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c4612tl c4612tr (by decide +kernel) c4612tl_closed c4612tr_closed
noncomputable def c4612 : VerifiedNonhalting4 := ⟨c4612M,
  GhostNGram.check_neverHalts c4612M c4612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4612t_closed)⟩
noncomputable def c4613M : Machine 4 := unpackMachine4 3009895497
noncomputable def c4613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0ff3cbc3d33c83f203c7cfcc0c40fc00c3c3c33f0c3d
noncomputable def c4613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4613t⟩
theorem c4613t_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613t.values = true := by
  decide +kernel
noncomputable def c4613 : VerifiedNonhalting4 := ⟨c4613M,
  GhostNGram.check_neverHalts c4613M c4613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4613t_closed)⟩
noncomputable def c4614M : Machine 4 := unpackMachine4 3009919497
noncomputable def c4614tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33133f3cfcc0c4f3c00c0c3cf0f3f3c
noncomputable def c4614tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf7c3d0cf703d03c70f100f4c3d
noncomputable def c4614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c4614tll c4614tlr
noncomputable def c4614trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cff2ffcbcf2fcf40f233c83f2
noncomputable def c4614trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333fc0f030ccc3f30ff0f
noncomputable def c4614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c4614trl c4614trr
noncomputable def c4614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c4614tl c4614tr
noncomputable def c4614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4614t⟩
theorem c4614tll_closed : every (GhostNGram.checkLocal c4614M c4614S 1) c4614tll.values = true := by
  decide +kernel
theorem c4614tlr_closed : every (GhostNGram.checkLocal c4614M c4614S 1) c4614tlr.values = true := by
  decide +kernel
theorem c4614tl_closed : every (GhostNGram.checkLocal c4614M c4614S 1) c4614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c4614tll c4614tlr (by decide +kernel) c4614tll_closed c4614tlr_closed
theorem c4614trl_closed : every (GhostNGram.checkLocal c4614M c4614S 1) c4614trl.values = true := by
  decide +kernel
theorem c4614trr_closed : every (GhostNGram.checkLocal c4614M c4614S 1) c4614trr.values = true := by
  decide +kernel
theorem c4614tr_closed : every (GhostNGram.checkLocal c4614M c4614S 1) c4614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c4614trl c4614trr (by decide +kernel) c4614trl_closed c4614trr_closed
theorem c4614t_closed : every (GhostNGram.checkLocal c4614M c4614S 1) c4614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c4614tl c4614tr (by decide +kernel) c4614tl_closed c4614tr_closed
noncomputable def c4614 : VerifiedNonhalting4 := ⟨c4614M,
  GhostNGram.check_neverHalts c4614M c4614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4614t_closed)⟩
noncomputable def c4615M : Machine 4 := unpackMachine4 3076967497
noncomputable def c4615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf133cb0f1c0c40f133c70fc33f3c3c00c303003f3cfc
noncomputable def c4615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03ffcecf38fcef00cc0ef038ff20fcb3f2ffc83ce
noncomputable def c4615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4615tl c4615tr
noncomputable def c4615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4615t⟩
theorem c4615tl_closed : every (GhostNGram.checkLocal c4615M c4615S 1) c4615tl.values = true := by
  decide +kernel
theorem c4615tr_closed : every (GhostNGram.checkLocal c4615M c4615S 1) c4615tr.values = true := by
  decide +kernel
theorem c4615t_closed : every (GhostNGram.checkLocal c4615M c4615S 1) c4615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4615tl c4615tr (by decide +kernel) c4615tl_closed c4615tr_closed
noncomputable def c4615 : VerifiedNonhalting4 := ⟨c4615M,
  GhostNGram.check_neverHalts c4615M c4615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4615t_closed)⟩
noncomputable def c4616M : Machine 4 := unpackMachine4 3080167497
noncomputable def c4616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0f0fc8c0ef0380f133c8cfc00c3c3cc0c7cf2
noncomputable def c4616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4616t⟩
theorem c4616t_closed : every (GhostNGram.checkLocal c4616M c4616S 1) c4616t.values = true := by
  decide +kernel
noncomputable def c4616 : VerifiedNonhalting4 := ⟨c4616M,
  GhostNGram.check_neverHalts c4616M c4616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4616t_closed)⟩
noncomputable def c4617M : Machine 4 := unpackMachine4 3092967497
noncomputable def c4617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03f00cc0e0fc800ef038cf2c0c40f1f0f003000f0c3c33f3cf2
noncomputable def c4617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4617t⟩
theorem c4617t_closed : every (GhostNGram.checkLocal c4617M c4617S 1) c4617t.values = true := by
  decide +kernel
noncomputable def c4617 : VerifiedNonhalting4 := ⟨c4617M,
  GhostNGram.check_neverHalts c4617M c4617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4617t_closed)⟩
noncomputable def c4618M : Machine 4 := unpackMachine4 3102567497
noncomputable def c4618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb03103c4cfc00c0c3cf0f0031
noncomputable def c4618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc0ef3c83f2303bc03
noncomputable def c4618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4618tl c4618tr
noncomputable def c4618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4618t⟩
theorem c4618tl_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618tl.values = true := by
  decide +kernel
theorem c4618tr_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618tr.values = true := by
  decide +kernel
theorem c4618t_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4618tl c4618tr (by decide +kernel) c4618tl_closed c4618tr_closed
noncomputable def c4618 : VerifiedNonhalting4 := ⟨c4618M,
  GhostNGram.check_neverHalts c4618M c4618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4618t_closed)⟩
noncomputable def c4619M : Machine 4 := unpackMachine4 3118567497
noncomputable def c4619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0f0fc8c3ef0f80f133c8cfc00c3c3cc0c7cf2
noncomputable def c4619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4619t⟩
theorem c4619t_closed : every (GhostNGram.checkLocal c4619M c4619S 1) c4619t.values = true := by
  decide +kernel
noncomputable def c4619 : VerifiedNonhalting4 := ⟨c4619M,
  GhostNGram.check_neverHalts c4619M c4619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4619t_closed)⟩
noncomputable def c4620M : Machine 4 := unpackMachine4 3124967497
noncomputable def c4620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0f30fbcf20fcbc3e03c7cfcc0c40fc00c3c3c33f0cf2
noncomputable def c4620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4620t⟩
theorem c4620t_closed : every (GhostNGram.checkLocal c4620M c4620S 1) c4620t.values = true := by
  decide +kernel
noncomputable def c4620 : VerifiedNonhalting4 := ⟨c4620M,
  GhostNGram.check_neverHalts c4620M c4620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4620t_closed)⟩
noncomputable def c4621M : Machine 4 := unpackMachine4 3137767497
noncomputable def c4621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fcf20fcbc03c0c40f100c3c3c33f0cf2
noncomputable def c4621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4621t⟩
theorem c4621t_closed : every (GhostNGram.checkLocal c4621M c4621S 1) c4621t.values = true := by
  decide +kernel
noncomputable def c4621 : VerifiedNonhalting4 := ⟨c4621M,
  GhostNGram.check_neverHalts c4621M c4621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4621t_closed)⟩
noncomputable def c4622M : Machine 4 := unpackMachine4 3265775497
noncomputable def c4622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333703103c70f1f0f0cfc00c3c30c0f3cfc
noncomputable def c4622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffc8c33f0cf3f233cbcf20fc8ff2
noncomputable def c4622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4622tl c4622tr
noncomputable def c4622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4622t⟩
theorem c4622tl_closed : every (GhostNGram.checkLocal c4622M c4622S 1) c4622tl.values = true := by
  decide +kernel
theorem c4622tr_closed : every (GhostNGram.checkLocal c4622M c4622S 1) c4622tr.values = true := by
  decide +kernel
theorem c4622t_closed : every (GhostNGram.checkLocal c4622M c4622S 1) c4622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4622tl c4622tr (by decide +kernel) c4622tl_closed c4622tr_closed
noncomputable def c4622 : VerifiedNonhalting4 := ⟨c4622M,
  GhostNGram.check_neverHalts c4622M c4622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4622t_closed)⟩
noncomputable def c4623M : Machine 4 := unpackMachine4 3265815497
noncomputable def c4623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fcf0cfcc0c433c00c3c30f0f0f3c
noncomputable def c4623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3cc3f2f334cf2f3cbc33
noncomputable def c4623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4623tl c4623tr
noncomputable def c4623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4623t⟩
theorem c4623tl_closed : every (GhostNGram.checkLocal c4623M c4623S 1) c4623tl.values = true := by
  decide +kernel
theorem c4623tr_closed : every (GhostNGram.checkLocal c4623M c4623S 1) c4623tr.values = true := by
  decide +kernel
theorem c4623t_closed : every (GhostNGram.checkLocal c4623M c4623S 1) c4623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4623tl c4623tr (by decide +kernel) c4623tl_closed c4623tr_closed
noncomputable def c4623 : VerifiedNonhalting4 := ⟨c4623M,
  GhostNGram.check_neverHalts c4623M c4623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4623t_closed)⟩
noncomputable def c4624M : Machine 4 := unpackMachine4 3265823497
noncomputable def c4624tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3be766522c0003d9947943be746522c00038003794000000006032f480001803bf20001e50003d194794
noncomputable def c4624tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11b3287400059942810000ca3287400000032813be748da2c0ef9da368b03bd40000a040005194281
noncomputable def c4624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029047806128) c4624tll c4624tlr
noncomputable def c4624tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1df1b3274c077b28c9d301de3b3274df9780004830000ca14e080778005caa01de000143c0778ecca6501de3b46d34077c6d1b4d000f68d98f4003d99463d3bf201d98f4003d23663d01deca46d340000065382
noncomputable def c4624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2170971765541) c4624tl c4624tr
noncomputable def c4624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5a36a46c01dacca51948da23b45948c6cc1d98ca300018000), (unpackWindows 5 3 5 0x1df97e5e03bc0038000), c4624t⟩
theorem c4624tll_closed : every (GhostNGram.checkLocal c4624M c4624S 2) c4624tll.values = true := by
  decide +kernel
theorem c4624tlr_closed : every (GhostNGram.checkLocal c4624M c4624S 2) c4624tlr.values = true := by
  decide +kernel
theorem c4624tl_closed : every (GhostNGram.checkLocal c4624M c4624S 2) c4624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029047806128) c4624tll c4624tlr (by decide +kernel) c4624tll_closed c4624tlr_closed
theorem c4624tr_closed : every (GhostNGram.checkLocal c4624M c4624S 2) c4624tr.values = true := by
  decide +kernel
theorem c4624t_closed : every (GhostNGram.checkLocal c4624M c4624S 2) c4624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2170971765541) c4624tl c4624tr (by decide +kernel) c4624tl_closed c4624tr_closed
noncomputable def c4624 : VerifiedNonhalting4 := ⟨c4624M,
  GhostNGram.check_neverHalts c4624M c4624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4624t_closed)⟩
noncomputable def c4625M : Machine 4 := unpackMachine4 3265895497
noncomputable def c4625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f40f10fc7ffc0ff0ffcc0c7c3c3fc3ff0f3c0030f0c0cf00fc0cfc
noncomputable def c4625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03c3f2f0ccccf33c8ffdfff43fd33f7cfdcff7cf2
noncomputable def c4625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4625tl c4625tr
noncomputable def c4625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4625t⟩
theorem c4625tl_closed : every (GhostNGram.checkLocal c4625M c4625S 1) c4625tl.values = true := by
  decide +kernel
theorem c4625tr_closed : every (GhostNGram.checkLocal c4625M c4625S 1) c4625tr.values = true := by
  decide +kernel
theorem c4625t_closed : every (GhostNGram.checkLocal c4625M c4625S 1) c4625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4625tl c4625tr (by decide +kernel) c4625tl_closed c4625tr_closed
noncomputable def c4625 : VerifiedNonhalting4 := ⟨c4625M,
  GhostNGram.check_neverHalts c4625M c4625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4625t_closed)⟩
noncomputable def c4626M : Machine 4 := unpackMachine4 3332967497
noncomputable def c4626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbc3103c70f133f3cfc00c303cf0f3031
noncomputable def c4626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff338c33f0cfff20fcb3f23fc8cce
noncomputable def c4626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4626tl c4626tr
noncomputable def c4626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4626t⟩
theorem c4626tl_closed : every (GhostNGram.checkLocal c4626M c4626S 1) c4626tl.values = true := by
  decide +kernel
theorem c4626tr_closed : every (GhostNGram.checkLocal c4626M c4626S 1) c4626tr.values = true := by
  decide +kernel
theorem c4626t_closed : every (GhostNGram.checkLocal c4626M c4626S 1) c4626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4626tl c4626tr (by decide +kernel) c4626tl_closed c4626tr_closed
noncomputable def c4626 : VerifiedNonhalting4 := ⟨c4626M,
  GhostNGram.check_neverHalts c4626M c4626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4626t_closed)⟩
noncomputable def c4627M : Machine 4 := unpackMachine4 3342567497
noncomputable def c4627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103cb031f0c40f133f3cfc00c0c3cf0f0031
noncomputable def c4627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ff03cccef33bc33cfc8ff233cbcf20fcbff2
noncomputable def c4627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4627tl c4627tr
noncomputable def c4627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4627t⟩
theorem c4627tl_closed : every (GhostNGram.checkLocal c4627M c4627S 1) c4627tl.values = true := by
  decide +kernel
theorem c4627tr_closed : every (GhostNGram.checkLocal c4627M c4627S 1) c4627tr.values = true := by
  decide +kernel
theorem c4627t_closed : every (GhostNGram.checkLocal c4627M c4627S 1) c4627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4627tl c4627tr (by decide +kernel) c4627tl_closed c4627tr_closed
noncomputable def c4627 : VerifiedNonhalting4 := ⟨c4627M,
  GhostNGram.check_neverHalts c4627M c4627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4627t_closed)⟩
noncomputable def c4628M : Machine 4 := unpackMachine4 3358567497
noncomputable def c4628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80f1c3c4cf2f3f303100c3c3c33f3c31
noncomputable def c4628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3fcce3fcbff2333bc33
noncomputable def c4628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4628tl c4628tr
noncomputable def c4628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4628t⟩
theorem c4628tl_closed : every (GhostNGram.checkLocal c4628M c4628S 1) c4628tl.values = true := by
  decide +kernel
theorem c4628tr_closed : every (GhostNGram.checkLocal c4628M c4628S 1) c4628tr.values = true := by
  decide +kernel
theorem c4628t_closed : every (GhostNGram.checkLocal c4628M c4628S 1) c4628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4628tl c4628tr (by decide +kernel) c4628tl_closed c4628tr_closed
noncomputable def c4628 : VerifiedNonhalting4 := ⟨c4628M,
  GhostNGram.check_neverHalts c4628M c4628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4628t_closed)⟩
noncomputable def c4629M : Machine 4 := unpackMachine4 3364967497
noncomputable def c4629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03ccfef3c83f2f3fbc3103c4cfc00c3c3cc0c4cf2
noncomputable def c4629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4629t⟩
theorem c4629t_closed : every (GhostNGram.checkLocal c4629M c4629S 1) c4629t.values = true := by
  decide +kernel
noncomputable def c4629 : VerifiedNonhalting4 := ⟨c4629M,
  GhostNGram.check_neverHalts c4629M c4629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4629t_closed)⟩
noncomputable def c4630M : Machine 4 := unpackMachine4 3374567497
noncomputable def c4630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03ccfef3c83f2f3fbc3103c4cfc00c3c3cc0c4cf2
noncomputable def c4630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4630t⟩
theorem c4630t_closed : every (GhostNGram.checkLocal c4630M c4630S 1) c4630t.values = true := by
  decide +kernel
noncomputable def c4630 : VerifiedNonhalting4 := ⟨c4630M,
  GhostNGram.check_neverHalts c4630M c4630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4630t_closed)⟩
noncomputable def c4631M : Machine 4 := unpackMachine4 3393775497
noncomputable def c4631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333703103c70f1f0f0cfc00c3c30c0f3cfc
noncomputable def c4631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fff230cfc330fcb3f2f0c8cf2f3c8ff2
noncomputable def c4631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4631tl c4631tr
noncomputable def c4631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4631t⟩
theorem c4631tl_closed : every (GhostNGram.checkLocal c4631M c4631S 1) c4631tl.values = true := by
  decide +kernel
theorem c4631tr_closed : every (GhostNGram.checkLocal c4631M c4631S 1) c4631tr.values = true := by
  decide +kernel
theorem c4631t_closed : every (GhostNGram.checkLocal c4631M c4631S 1) c4631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4631tl c4631tr (by decide +kernel) c4631tl_closed c4631tr_closed
noncomputable def c4631 : VerifiedNonhalting4 := ⟨c4631M,
  GhostNGram.check_neverHalts c4631M c4631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4631t_closed)⟩
noncomputable def c4632M : Machine 4 := unpackMachine4 3393783497
noncomputable def c4632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc034ccdc0c40f1c3c4cfcf3f0c3c00c3c30f0f0031
noncomputable def c4632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03f3f23fcbff233cbcf2f0c80f2c3c83f2
noncomputable def c4632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4632tl c4632tr
noncomputable def c4632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4632t⟩
theorem c4632tl_closed : every (GhostNGram.checkLocal c4632M c4632S 1) c4632tl.values = true := by
  decide +kernel
theorem c4632tr_closed : every (GhostNGram.checkLocal c4632M c4632S 1) c4632tr.values = true := by
  decide +kernel
theorem c4632t_closed : every (GhostNGram.checkLocal c4632M c4632S 1) c4632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4632tl c4632tr (by decide +kernel) c4632tl_closed c4632tr_closed
noncomputable def c4632 : VerifiedNonhalting4 := ⟨c4632M,
  GhostNGram.check_neverHalts c4632M c4632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4632t_closed)⟩
noncomputable def c4633M : Machine 4 := unpackMachine4 3393799497
noncomputable def c4633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0c40f1c3c4cfcf3f0c3c00c3c30f0f0031
noncomputable def c4633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ff03cff2ffcbc33f3c83f203cb0f233cb3f2
noncomputable def c4633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4633tl c4633tr
noncomputable def c4633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4633t⟩
theorem c4633tl_closed : every (GhostNGram.checkLocal c4633M c4633S 1) c4633tl.values = true := by
  decide +kernel
theorem c4633tr_closed : every (GhostNGram.checkLocal c4633M c4633S 1) c4633tr.values = true := by
  decide +kernel
theorem c4633t_closed : every (GhostNGram.checkLocal c4633M c4633S 1) c4633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4633tl c4633tr (by decide +kernel) c4633tl_closed c4633tr_closed
noncomputable def c4633 : VerifiedNonhalting4 := ⟨c4633M,
  GhostNGram.check_neverHalts c4633M c4633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4633t_closed)⟩
noncomputable def c4634M : Machine 4 := unpackMachine4 3393823497
noncomputable def c4634tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7d66c8da381f59b2cc8d87d676c32361f5980768e0000e000de50003d99679400000000601e9380001803bf60001e50003e196794
noncomputable def c4634tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e19663d0000cb32c740005b0cb1d7ede01db09400061962813bd40000a04000000328100016658a076f48003b1d
noncomputable def c4634tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2154423347424) c4634tll c4634tlr
noncomputable def c4634trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x194e08077da36c5501df6c32db76f480003823bea3b46d34efac6d1b4d000f1b618f4efad991b4d3beb8646d34077b236c55
noncomputable def c4634trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77db0cadb7ede000120c077800050f01decb32b6cefa8ed89b201de00176a8efad9969b23beb865a6c8efac6d89b2
noncomputable def c4634tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53236610) c4634trl c4634trr
noncomputable def c4634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1030136628797) c4634tl c4634tr
noncomputable def c4634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x11b6076c5a36646d865accb00768da23b470c8d991b618cb300018000), (unpackWindows 7 3 5 0x77ecefabf6f01dfb7a40038000), c4634t⟩
theorem c4634tll_closed : every (GhostNGram.checkLocal c4634M c4634S 2) c4634tll.values = true := by
  decide +kernel
theorem c4634tlr_closed : every (GhostNGram.checkLocal c4634M c4634S 2) c4634tlr.values = true := by
  decide +kernel
theorem c4634tl_closed : every (GhostNGram.checkLocal c4634M c4634S 2) c4634tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2154423347424) c4634tll c4634tlr (by decide +kernel) c4634tll_closed c4634tlr_closed
theorem c4634trl_closed : every (GhostNGram.checkLocal c4634M c4634S 2) c4634trl.values = true := by
  decide +kernel
theorem c4634trr_closed : every (GhostNGram.checkLocal c4634M c4634S 2) c4634trr.values = true := by
  decide +kernel
theorem c4634tr_closed : every (GhostNGram.checkLocal c4634M c4634S 2) c4634tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53236610) c4634trl c4634trr (by decide +kernel) c4634trl_closed c4634trr_closed
theorem c4634t_closed : every (GhostNGram.checkLocal c4634M c4634S 2) c4634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1030136628797) c4634tl c4634tr (by decide +kernel) c4634tl_closed c4634tr_closed
noncomputable def c4634 : VerifiedNonhalting4 := ⟨c4634M,
  GhostNGram.check_neverHalts c4634M c4634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4634t_closed)⟩
noncomputable def c4635M : Machine 4 := unpackMachine4 3393839497
noncomputable def c4635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f1c3c4ccd33f3cfc00c3c30f0f3031
noncomputable def c4635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f3fcbff233cbcf20fcbc33
noncomputable def c4635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4635tl c4635tr
noncomputable def c4635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4635t⟩
theorem c4635tl_closed : every (GhostNGram.checkLocal c4635M c4635S 1) c4635tl.values = true := by
  decide +kernel
theorem c4635tr_closed : every (GhostNGram.checkLocal c4635M c4635S 1) c4635tr.values = true := by
  decide +kernel
theorem c4635t_closed : every (GhostNGram.checkLocal c4635M c4635S 1) c4635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4635tl c4635tr (by decide +kernel) c4635tl_closed c4635tr_closed
noncomputable def c4635 : VerifiedNonhalting4 := ⟨c4635M,
  GhostNGram.check_neverHalts c4635M c4635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4635t_closed)⟩
noncomputable def c4636M : Machine 4 := unpackMachine4 3393855497
noncomputable def c4636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0ff3cbc3233c83f233f703103c7c3c00c3c3033f3cfd
noncomputable def c4636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4636t⟩
theorem c4636t_closed : every (GhostNGram.checkLocal c4636M c4636S 1) c4636t.values = true := by
  decide +kernel
noncomputable def c4636 : VerifiedNonhalting4 := ⟨c4636M,
  GhostNGram.check_neverHalts c4636M c4636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4636t_closed)⟩
noncomputable def c4637M : Machine 4 := unpackMachine4 3393879497
noncomputable def c4637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0ff3cbc3233c83f233f703103c7c3c00c3c3033f3cfd
noncomputable def c4637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4637t⟩
theorem c4637t_closed : every (GhostNGram.checkLocal c4637M c4637S 1) c4637t.values = true := by
  decide +kernel
noncomputable def c4637 : VerifiedNonhalting4 := ⟨c4637M,
  GhostNGram.check_neverHalts c4637M c4637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4637t_closed)⟩
noncomputable def c4638M : Machine 4 := unpackMachine4 3393895497
noncomputable def c4638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f40f10fc7ffc0ff0ffcc0c7c3c3fc3ff0f3c0030f0c0cf00fc0cfc
noncomputable def c4638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0f0fcbc33333ccf2fff7c32cff4cfdf3f43fd3ff7cf2
noncomputable def c4638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4638tl c4638tr
noncomputable def c4638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4638t⟩
theorem c4638tl_closed : every (GhostNGram.checkLocal c4638M c4638S 1) c4638tl.values = true := by
  decide +kernel
theorem c4638tr_closed : every (GhostNGram.checkLocal c4638M c4638S 1) c4638tr.values = true := by
  decide +kernel
theorem c4638t_closed : every (GhostNGram.checkLocal c4638M c4638S 1) c4638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4638tl c4638tr (by decide +kernel) c4638tl_closed c4638tr_closed
noncomputable def c4638 : VerifiedNonhalting4 := ⟨c4638M,
  GhostNGram.check_neverHalts c4638M c4638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4638t_closed)⟩
noncomputable def c4639M : Machine 4 := unpackMachine4 3457767497
noncomputable def c4639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcf20fcbc33c0c40f100c3c3c33f0cf2
noncomputable def c4639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4639t⟩
theorem c4639t_closed : every (GhostNGram.checkLocal c4639M c4639S 1) c4639t.values = true := by
  decide +kernel
noncomputable def c4639 : VerifiedNonhalting4 := ⟨c4639M,
  GhostNGram.check_neverHalts c4639M c4639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4639t_closed)⟩
noncomputable def c4640M : Machine 4 := unpackMachine4 3585767497
noncomputable def c4640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03ccf2f3c83f2f3f303100c3c3c33f00f1
noncomputable def c4640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4640t⟩
theorem c4640t_closed : every (GhostNGram.checkLocal c4640M c4640S 1) c4640t.values = true := by
  decide +kernel
noncomputable def c4640 : VerifiedNonhalting4 := ⟨c4640M,
  GhostNGram.check_neverHalts c4640M c4640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4640t_closed)⟩
noncomputable def c4641M : Machine 4 := unpackMachine4 3649775497
noncomputable def c4641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc33703103c70f1f0f0cfc00c003cc0f3cfc
noncomputable def c4641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fff230cfc330fcb3f2f334cf2f3c8ff2
noncomputable def c4641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4641tl c4641tr
noncomputable def c4641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4641t⟩
theorem c4641tl_closed : every (GhostNGram.checkLocal c4641M c4641S 1) c4641tl.values = true := by
  decide +kernel
theorem c4641tr_closed : every (GhostNGram.checkLocal c4641M c4641S 1) c4641tr.values = true := by
  decide +kernel
theorem c4641t_closed : every (GhostNGram.checkLocal c4641M c4641S 1) c4641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4641tl c4641tr (by decide +kernel) c4641tl_closed c4641tr_closed
noncomputable def c4641 : VerifiedNonhalting4 := ⟨c4641M,
  GhostNGram.check_neverHalts c4641M c4641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4641t_closed)⟩
noncomputable def c4642M : Machine 4 := unpackMachine4 3649799497
noncomputable def c4642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf33703103c70f133f3cfc00c0c3cf0f0031
noncomputable def c4642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fff2f0cf00f0fcb3f2c3c8cf2f3c8ff2
noncomputable def c4642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4642tl c4642tr
noncomputable def c4642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4642t⟩
theorem c4642tl_closed : every (GhostNGram.checkLocal c4642M c4642S 1) c4642tl.values = true := by
  decide +kernel
theorem c4642tr_closed : every (GhostNGram.checkLocal c4642M c4642S 1) c4642tr.values = true := by
  decide +kernel
theorem c4642t_closed : every (GhostNGram.checkLocal c4642M c4642S 1) c4642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4642tl c4642tr (by decide +kernel) c4642tl_closed c4642tr_closed
noncomputable def c4642 : VerifiedNonhalting4 := ⟨c4642M,
  GhostNGram.check_neverHalts c4642M c4642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4642t_closed)⟩
noncomputable def c4643M : Machine 4 := unpackMachine4 3649815497
noncomputable def c4643tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c33f3c3c0cf0f3c0cc0f3000c0c30f0c3f30
noncomputable def c4643tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3373f1c03730dccc40f13ff3ffcc0c70f1
noncomputable def c4643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c4643tll c4643tlr
noncomputable def c4643trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8cf2f3c83f2cf34fcd3337ccd0f37fcd
noncomputable def c4643trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccff3ccff3f0cff3333cfff3
noncomputable def c4643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4643trl c4643trr
noncomputable def c4643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4643tl c4643tr
noncomputable def c4643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4643t⟩
theorem c4643tll_closed : every (GhostNGram.checkLocal c4643M c4643S 1) c4643tll.values = true := by
  decide +kernel
theorem c4643tlr_closed : every (GhostNGram.checkLocal c4643M c4643S 1) c4643tlr.values = true := by
  decide +kernel
theorem c4643tl_closed : every (GhostNGram.checkLocal c4643M c4643S 1) c4643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c4643tll c4643tlr (by decide +kernel) c4643tll_closed c4643tlr_closed
theorem c4643trl_closed : every (GhostNGram.checkLocal c4643M c4643S 1) c4643trl.values = true := by
  decide +kernel
theorem c4643trr_closed : every (GhostNGram.checkLocal c4643M c4643S 1) c4643trr.values = true := by
  decide +kernel
theorem c4643tr_closed : every (GhostNGram.checkLocal c4643M c4643S 1) c4643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4643trl c4643trr (by decide +kernel) c4643trl_closed c4643trr_closed
theorem c4643t_closed : every (GhostNGram.checkLocal c4643M c4643S 1) c4643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4643tl c4643tr (by decide +kernel) c4643tl_closed c4643tr_closed
noncomputable def c4643 : VerifiedNonhalting4 := ⟨c4643M,
  GhostNGram.check_neverHalts c4643M c4643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4643t_closed)⟩
noncomputable def c4644M : Machine 4 := unpackMachine4 3649823497
noncomputable def c4644tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x324c91d3bea00258f400049922810000000ca0400045922810000c8b2474003c592794000f2649e50003800379400000000600efa8000794000e9649e50ef50000281
noncomputable def c4644tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1dec8b232c077b24c8cb7d5e000120c077800050f01de04b232c00000653820000c914e08003a59263d000f16458f4003c99163d01de04b25540778005aaa
noncomputable def c4644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 978916925) c4644tl c4644tr
noncomputable def c4644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x932516492c949918b229645926322c025800240018000), (unpackWindows 4 3 5 0x3bea03bc0038000), c4644t⟩
theorem c4644tl_closed : every (GhostNGram.checkLocal c4644M c4644S 2) c4644tl.values = true := by
  decide +kernel
theorem c4644tr_closed : every (GhostNGram.checkLocal c4644M c4644S 2) c4644tr.values = true := by
  decide +kernel
theorem c4644t_closed : every (GhostNGram.checkLocal c4644M c4644S 2) c4644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 978916925) c4644tl c4644tr (by decide +kernel) c4644tl_closed c4644tr_closed
noncomputable def c4644 : VerifiedNonhalting4 := ⟨c4644M,
  GhostNGram.check_neverHalts c4644M c4644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4644t_closed)⟩
noncomputable def c4645M : Machine 4 := unpackMachine4 3649839497
noncomputable def c4645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13337cfc00c3c3c33f3031
noncomputable def c4645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3fff2f3c83f23fcbc33
noncomputable def c4645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4645tl c4645tr
noncomputable def c4645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4645t⟩
theorem c4645tl_closed : every (GhostNGram.checkLocal c4645M c4645S 1) c4645tl.values = true := by
  decide +kernel
theorem c4645tr_closed : every (GhostNGram.checkLocal c4645M c4645S 1) c4645tr.values = true := by
  decide +kernel
theorem c4645t_closed : every (GhostNGram.checkLocal c4645M c4645S 1) c4645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4645tl c4645tr (by decide +kernel) c4645tl_closed c4645tr_closed
noncomputable def c4645 : VerifiedNonhalting4 := ⟨c4645M,
  GhostNGram.check_neverHalts c4645M c4645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4645t_closed)⟩
noncomputable def c4646M : Machine 4 := unpackMachine4 3649895497
noncomputable def c4646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d03c43f1fff03fc3ff3031f0f0ff0ffc3cf000c0cf00fc0cfc
noncomputable def c4646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03c3f2f0ccccf33c8ffdfff43fd33f7cfdcff7cf2
noncomputable def c4646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4646tl c4646tr
noncomputable def c4646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4646t⟩
theorem c4646tl_closed : every (GhostNGram.checkLocal c4646M c4646S 1) c4646tl.values = true := by
  decide +kernel
theorem c4646tr_closed : every (GhostNGram.checkLocal c4646M c4646S 1) c4646tr.values = true := by
  decide +kernel
theorem c4646t_closed : every (GhostNGram.checkLocal c4646M c4646S 1) c4646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4646tl c4646tr (by decide +kernel) c4646tl_closed c4646tr_closed
noncomputable def c4646 : VerifiedNonhalting4 := ⟨c4646M,
  GhostNGram.check_neverHalts c4646M c4646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4646t_closed)⟩
noncomputable def c4647M : Machine 4 := unpackMachine4 3649919497
noncomputable def c4647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0ff73fd33f40fdc3f7cfd0fc703103c4cfc00c3c3c3ff303d
noncomputable def c4647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fff3f03c3cf0fcccf3f3cc3f233cbcf2f0ccff3
noncomputable def c4647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4647tl c4647tr
noncomputable def c4647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4647t⟩
theorem c4647tl_closed : every (GhostNGram.checkLocal c4647M c4647S 1) c4647tl.values = true := by
  decide +kernel
theorem c4647tr_closed : every (GhostNGram.checkLocal c4647M c4647S 1) c4647tr.values = true := by
  decide +kernel
theorem c4647t_closed : every (GhostNGram.checkLocal c4647M c4647S 1) c4647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4647tl c4647tr (by decide +kernel) c4647tl_closed c4647tr_closed
noncomputable def c4647 : VerifiedNonhalting4 := ⟨c4647M,
  GhostNGram.check_neverHalts c4647M c4647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4647t_closed)⟩
noncomputable def c4648M : Machine 4 := unpackMachine4 3716967497
noncomputable def c4648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cb03103c70f1f0f0cfc00c003cc0f3cfc
noncomputable def c4648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcce30cfc33033b0cecfc8ff2ffc8cce
noncomputable def c4648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4648tl c4648tr
noncomputable def c4648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4648t⟩
theorem c4648tl_closed : every (GhostNGram.checkLocal c4648M c4648S 1) c4648tl.values = true := by
  decide +kernel
theorem c4648tr_closed : every (GhostNGram.checkLocal c4648M c4648S 1) c4648tr.values = true := by
  decide +kernel
theorem c4648t_closed : every (GhostNGram.checkLocal c4648M c4648S 1) c4648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4648tl c4648tr (by decide +kernel) c4648tl_closed c4648tr_closed
noncomputable def c4648 : VerifiedNonhalting4 := ⟨c4648M,
  GhostNGram.check_neverHalts c4648M c4648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4648t_closed)⟩
noncomputable def c4649M : Machine 4 := unpackMachine4 3726567497
noncomputable def c4649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb03103c70f133f3cfc00c0c3cf0f0031
noncomputable def c4649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fccef0cf00f3fcbff2f3c83f2cfc8cce
noncomputable def c4649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4649tl c4649tr
noncomputable def c4649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4649t⟩
theorem c4649tl_closed : every (GhostNGram.checkLocal c4649M c4649S 1) c4649tl.values = true := by
  decide +kernel
theorem c4649tr_closed : every (GhostNGram.checkLocal c4649M c4649S 1) c4649tr.values = true := by
  decide +kernel
theorem c4649t_closed : every (GhostNGram.checkLocal c4649M c4649S 1) c4649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4649tl c4649tr (by decide +kernel) c4649tl_closed c4649tr_closed
noncomputable def c4649 : VerifiedNonhalting4 := ⟨c4649M,
  GhostNGram.check_neverHalts c4649M c4649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4649t_closed)⟩
noncomputable def c4650M : Machine 4 := unpackMachine4 3742567497
noncomputable def c4650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203c70f133cbcfc00c3c3c33f3031
noncomputable def c4650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3fcce3fcbff2333bc33
noncomputable def c4650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4650tl c4650tr
noncomputable def c4650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4650t⟩
theorem c4650tl_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650tl.values = true := by
  decide +kernel
theorem c4650tr_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650tr.values = true := by
  decide +kernel
theorem c4650t_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4650tl c4650tr (by decide +kernel) c4650tl_closed c4650tr_closed
noncomputable def c4650 : VerifiedNonhalting4 := ⟨c4650M,
  GhostNGram.check_neverHalts c4650M c4650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4650t_closed)⟩
noncomputable def c4651M : Machine 4 := unpackMachine4 3748967497
noncomputable def c4651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f0fc8cfef3f80f133c8cfc00c3c3cc0c7cf2
noncomputable def c4651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4651t⟩
theorem c4651t_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651t.values = true := by
  decide +kernel
noncomputable def c4651 : VerifiedNonhalting4 := ⟨c4651M,
  GhostNGram.check_neverHalts c4651M c4651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4651t_closed)⟩
noncomputable def c4652M : Machine 4 := unpackMachine4 3758567497
noncomputable def c4652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f0fc8cfef3f80f133c8cfc00c3c3cc0c7cf2
noncomputable def c4652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4652t⟩
theorem c4652t_closed : every (GhostNGram.checkLocal c4652M c4652S 1) c4652t.values = true := by
  decide +kernel
noncomputable def c4652 : VerifiedNonhalting4 := ⟨c4652M,
  GhostNGram.check_neverHalts c4652M c4652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4652t_closed)⟩
noncomputable def c4653M : Machine 4 := unpackMachine4 3777775497
noncomputable def c4653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c70f1c037cfc00c3c3c33f3031
noncomputable def c4653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fff20fcb3f23fcbc33
noncomputable def c4653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4653tl c4653tr
noncomputable def c4653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4653t⟩
theorem c4653tl_closed : every (GhostNGram.checkLocal c4653M c4653S 1) c4653tl.values = true := by
  decide +kernel
theorem c4653tr_closed : every (GhostNGram.checkLocal c4653M c4653S 1) c4653tr.values = true := by
  decide +kernel
theorem c4653t_closed : every (GhostNGram.checkLocal c4653M c4653S 1) c4653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4653tl c4653tr (by decide +kernel) c4653tl_closed c4653tr_closed
noncomputable def c4653 : VerifiedNonhalting4 := ⟨c4653M,
  GhostNGram.check_neverHalts c4653M c4653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4653t_closed)⟩
noncomputable def c4654M : Machine 4 := unpackMachine4 3777815497
noncomputable def c4654tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cfcc3c3c0cf033000c0c30f0c0f30
noncomputable def c4654tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c700dcc3733133f3cfcc0c40f1
noncomputable def c4654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c4654tll c4654tlr
noncomputable def c4654trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333fcbff2f0cfcf23337ccd33c83f2
noncomputable def c4654trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccff3cfc0ffc3fccf
noncomputable def c4654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c4654trl c4654trr
noncomputable def c4654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4654tl c4654tr
noncomputable def c4654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4654t⟩
theorem c4654tll_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654tll.values = true := by
  decide +kernel
theorem c4654tlr_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654tlr.values = true := by
  decide +kernel
theorem c4654tl_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c4654tll c4654tlr (by decide +kernel) c4654tll_closed c4654tlr_closed
theorem c4654trl_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654trl.values = true := by
  decide +kernel
theorem c4654trr_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654trr.values = true := by
  decide +kernel
theorem c4654tr_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c4654trl c4654trr (by decide +kernel) c4654trl_closed c4654trr_closed
theorem c4654t_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4654tl c4654tr (by decide +kernel) c4654tl_closed c4654tr_closed
noncomputable def c4654 : VerifiedNonhalting4 := ⟨c4654M,
  GhostNGram.check_neverHalts c4654M c4654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4654t_closed)⟩
noncomputable def c4655M : Machine 4 := unpackMachine4 3777895497
noncomputable def c4655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f1fff03fc3ff3031f0f0ff0ffc3cf000c0cf00fc0cfc
noncomputable def c4655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc33f03fccff3cbffd33cb3fdc3f43fd3ff43f2
noncomputable def c4655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c4655tl c4655tr
noncomputable def c4655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4655t⟩
theorem c4655tl_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655tl.values = true := by
  decide +kernel
theorem c4655tr_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655tr.values = true := by
  decide +kernel
theorem c4655t_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c4655tl c4655tr (by decide +kernel) c4655tl_closed c4655tr_closed
noncomputable def c4655 : VerifiedNonhalting4 := ⟨c4655M,
  GhostNGram.check_neverHalts c4655M c4655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4655t_closed)⟩
noncomputable def c4656M : Machine 4 := unpackMachine4 3969775497
noncomputable def c4656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33703103c70f1f0f0cfc00c0c3000f3cfc
noncomputable def c4656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fff2300fc030fcb3f2c0c8cf2f3c8ff2
noncomputable def c4656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4656tl c4656tr
noncomputable def c4656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4656t⟩
theorem c4656tl_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656tl.values = true := by
  decide +kernel
theorem c4656tr_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656tr.values = true := by
  decide +kernel
theorem c4656t_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4656tl c4656tr (by decide +kernel) c4656tl_closed c4656tr_closed
noncomputable def c4656 : VerifiedNonhalting4 := ⟨c4656M,
  GhostNGram.check_neverHalts c4656M c4656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4656t_closed)⟩
noncomputable def c4657M : Machine 4 := unpackMachine4 4033775497
noncomputable def c4657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fff2300f3f2c0c83f23fc80cd03c70f133f003030c003cf3f30cd
noncomputable def c4657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4657t⟩
theorem c4657t_closed : every (GhostNGram.checkLocal c4657M c4657S 1) c4657t.values = true := by
  decide +kernel
noncomputable def c4657 : VerifiedNonhalting4 := ⟨c4657M,
  GhostNGram.check_neverHalts c4657M c4657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4657t_closed)⟩
noncomputable def c4658M : Machine 4 := unpackMachine4 4097775497
noncomputable def c4658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334cfc00c0c3000f3cfc
noncomputable def c4658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003300fff20fcb3f23fc8003
noncomputable def c4658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4658tl c4658tr
noncomputable def c4658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4658t⟩
theorem c4658tl_closed : every (GhostNGram.checkLocal c4658M c4658S 1) c4658tl.values = true := by
  decide +kernel
theorem c4658tr_closed : every (GhostNGram.checkLocal c4658M c4658S 1) c4658tr.values = true := by
  decide +kernel
theorem c4658t_closed : every (GhostNGram.checkLocal c4658M c4658S 1) c4658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4658tl c4658tr (by decide +kernel) c4658tl_closed c4658tr_closed
noncomputable def c4658 : VerifiedNonhalting4 := ⟨c4658M,
  GhostNGram.check_neverHalts c4658M c4658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4658t_closed)⟩
noncomputable def c4659M : Machine 4 := unpackMachine4 4225775497
noncomputable def c4659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7cfc03c703c00c0c3000f0cfc
noncomputable def c4659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff2300f3f2c3370320fc8ff2
noncomputable def c4659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4659tl c4659tr
noncomputable def c4659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4659t⟩
theorem c4659tl_closed : every (GhostNGram.checkLocal c4659M c4659S 1) c4659tl.values = true := by
  decide +kernel
theorem c4659tr_closed : every (GhostNGram.checkLocal c4659M c4659S 1) c4659tr.values = true := by
  decide +kernel
theorem c4659t_closed : every (GhostNGram.checkLocal c4659M c4659S 1) c4659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4659tl c4659tr (by decide +kernel) c4659tl_closed c4659tr_closed
noncomputable def c4659 : VerifiedNonhalting4 := ⟨c4659M,
  GhostNGram.check_neverHalts c4659M c4659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4659t_closed)⟩
noncomputable def c4660M : Machine 4 := unpackMachine4 4289775497
noncomputable def c4660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d03c70f10034cfc00c0c3000f3cfc
noncomputable def c4660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff2300f3f2c3370320fc8ff2
noncomputable def c4660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4660tl c4660tr
noncomputable def c4660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4660t⟩
theorem c4660tl_closed : every (GhostNGram.checkLocal c4660M c4660S 1) c4660tl.values = true := by
  decide +kernel
theorem c4660tr_closed : every (GhostNGram.checkLocal c4660M c4660S 1) c4660tr.values = true := by
  decide +kernel
theorem c4660t_closed : every (GhostNGram.checkLocal c4660M c4660S 1) c4660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4660tl c4660tr (by decide +kernel) c4660tl_closed c4660tr_closed
noncomputable def c4660 : VerifiedNonhalting4 := ⟨c4660M,
  GhostNGram.check_neverHalts c4660M c4660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4660t_closed)⟩
noncomputable def c4661M : Machine 4 := unpackMachine4 4417775497
noncomputable def c4661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334cfc00c0c3000f3cfc
noncomputable def c4661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f300c00fc03cff2c0c83f2cfcbff2
noncomputable def c4661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4661tl c4661tr
noncomputable def c4661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4661t⟩
theorem c4661tl_closed : every (GhostNGram.checkLocal c4661M c4661S 1) c4661tl.values = true := by
  decide +kernel
theorem c4661tr_closed : every (GhostNGram.checkLocal c4661M c4661S 1) c4661tr.values = true := by
  decide +kernel
theorem c4661t_closed : every (GhostNGram.checkLocal c4661M c4661S 1) c4661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4661tl c4661tr (by decide +kernel) c4661tl_closed c4661tr_closed
noncomputable def c4661 : VerifiedNonhalting4 := ⟨c4661M,
  GhostNGram.check_neverHalts c4661M c4661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4661t_closed)⟩
noncomputable def c4662M : Machine 4 := unpackMachine4 4545775497
noncomputable def c4662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337cfc03c70f100f303c00c0c30f0c0cfc
noncomputable def c4662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcbff230cc3f23337ccdc0cb3f2
noncomputable def c4662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4662tl c4662tr
noncomputable def c4662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4662t⟩
theorem c4662tl_closed : every (GhostNGram.checkLocal c4662M c4662S 1) c4662tl.values = true := by
  decide +kernel
theorem c4662tr_closed : every (GhostNGram.checkLocal c4662M c4662S 1) c4662tr.values = true := by
  decide +kernel
theorem c4662t_closed : every (GhostNGram.checkLocal c4662M c4662S 1) c4662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4662tl c4662tr (by decide +kernel) c4662tl_closed c4662tr_closed
noncomputable def c4662 : VerifiedNonhalting4 := ⟨c4662M,
  GhostNGram.check_neverHalts c4662M c4662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4662t_closed)⟩
noncomputable def c4663M : Machine 4 := unpackMachine4 4673775497
noncomputable def c4663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337cfc03c70f100f303c00c0c30f0c0cfc
noncomputable def c4663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cff2ffc8c33f0c83f23337ccdc0cb3f2
noncomputable def c4663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4663tl c4663tr
noncomputable def c4663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4663t⟩
theorem c4663tl_closed : every (GhostNGram.checkLocal c4663M c4663S 1) c4663tl.values = true := by
  decide +kernel
theorem c4663tr_closed : every (GhostNGram.checkLocal c4663M c4663S 1) c4663tr.values = true := by
  decide +kernel
theorem c4663t_closed : every (GhostNGram.checkLocal c4663M c4663S 1) c4663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4663tl c4663tr (by decide +kernel) c4663tl_closed c4663tr_closed
noncomputable def c4663 : VerifiedNonhalting4 := ⟨c4663M,
  GhostNGram.check_neverHalts c4663M c4663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4663t_closed)⟩
noncomputable def c4664M : Machine 4 := unpackMachine4 4737775497
noncomputable def c4664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c4cfc00c0c3000f3cfc
noncomputable def c4664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33f0ccff2c0c83f2cfcbff2
noncomputable def c4664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4664tl c4664tr
noncomputable def c4664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4664t⟩
theorem c4664tl_closed : every (GhostNGram.checkLocal c4664M c4664S 1) c4664tl.values = true := by
  decide +kernel
theorem c4664tr_closed : every (GhostNGram.checkLocal c4664M c4664S 1) c4664tr.values = true := by
  decide +kernel
theorem c4664t_closed : every (GhostNGram.checkLocal c4664M c4664S 1) c4664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4664tl c4664tr (by decide +kernel) c4664tl_closed c4664tr_closed
noncomputable def c4664 : VerifiedNonhalting4 := ⟨c4664M,
  GhostNGram.check_neverHalts c4664M c4664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4664t_closed)⟩
noncomputable def c4665M : Machine 4 := unpackMachine4 4865775497
noncomputable def c4665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f133f3cfc03c40fc00c0c3000f30fc
noncomputable def c4665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffc8c33303f3f2c3370320fc8ff2
noncomputable def c4665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4665tl c4665tr
noncomputable def c4665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4665t⟩
theorem c4665tl_closed : every (GhostNGram.checkLocal c4665M c4665S 1) c4665tl.values = true := by
  decide +kernel
theorem c4665tr_closed : every (GhostNGram.checkLocal c4665M c4665S 1) c4665tr.values = true := by
  decide +kernel
theorem c4665t_closed : every (GhostNGram.checkLocal c4665M c4665S 1) c4665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4665tl c4665tr (by decide +kernel) c4665tl_closed c4665tr_closed
noncomputable def c4665 : VerifiedNonhalting4 := ⟨c4665M,
  GhostNGram.check_neverHalts c4665M c4665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4665t_closed)⟩
noncomputable def c4666M : Machine 4 := unpackMachine4 4929775497
noncomputable def c4666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fff230cf3f2c0c83f23fc80cd03c70f133f003030c003cf3f30cd
noncomputable def c4666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4666t⟩
theorem c4666t_closed : every (GhostNGram.checkLocal c4666M c4666S 1) c4666t.values = true := by
  decide +kernel
noncomputable def c4666 : VerifiedNonhalting4 := ⟨c4666M,
  GhostNGram.check_neverHalts c4666M c4666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4666t_closed)⟩
noncomputable def c4667M : Machine 4 := unpackMachine4 3969783497
noncomputable def c4667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x340cdc0c40f1c3c4cfcf3f0c3c00c0c30f0f0031
noncomputable def c4667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03f3f23fcbff233cbcf2c0c80f2c3c83f2
noncomputable def c4667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4667tl c4667tr
noncomputable def c4667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4667t⟩
theorem c4667tl_closed : every (GhostNGram.checkLocal c4667M c4667S 1) c4667tl.values = true := by
  decide +kernel
theorem c4667tr_closed : every (GhostNGram.checkLocal c4667M c4667S 1) c4667tr.values = true := by
  decide +kernel
theorem c4667t_closed : every (GhostNGram.checkLocal c4667M c4667S 1) c4667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4667tl c4667tr (by decide +kernel) c4667tl_closed c4667tr_closed
noncomputable def c4667 : VerifiedNonhalting4 := ⟨c4667M,
  GhostNGram.check_neverHalts c4667M c4667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4667t_closed)⟩
noncomputable def c4668M : Machine 4 := unpackMachine4 4033783497
noncomputable def c4668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d33f3cfc00c0c3030f0031
noncomputable def c4668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcbff2f00c3f2c0c80f2c3cb3f2
noncomputable def c4668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4668tl c4668tr
noncomputable def c4668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4668t⟩
theorem c4668tl_closed : every (GhostNGram.checkLocal c4668M c4668S 1) c4668tl.values = true := by
  decide +kernel
theorem c4668tr_closed : every (GhostNGram.checkLocal c4668M c4668S 1) c4668tr.values = true := by
  decide +kernel
theorem c4668t_closed : every (GhostNGram.checkLocal c4668M c4668S 1) c4668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4668tl c4668tr (by decide +kernel) c4668tl_closed c4668tr_closed
noncomputable def c4668 : VerifiedNonhalting4 := ⟨c4668M,
  GhostNGram.check_neverHalts c4668M c4668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4668t_closed)⟩
noncomputable def c4669M : Machine 4 := unpackMachine4 4097783497
noncomputable def c4669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3340f1c3c400d33f3cfc00c0c3030f0031
noncomputable def c4669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003c00fc03cfc8ff203cb0f20fcbff2
noncomputable def c4669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4669tl c4669tr
noncomputable def c4669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4669t⟩
theorem c4669tl_closed : every (GhostNGram.checkLocal c4669M c4669S 1) c4669tl.values = true := by
  decide +kernel
theorem c4669tr_closed : every (GhostNGram.checkLocal c4669M c4669S 1) c4669tr.values = true := by
  decide +kernel
theorem c4669t_closed : every (GhostNGram.checkLocal c4669M c4669S 1) c4669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4669tl c4669tr (by decide +kernel) c4669tl_closed c4669tr_closed
noncomputable def c4669 : VerifiedNonhalting4 := ⟨c4669M,
  GhostNGram.check_neverHalts c4669M c4669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4669t_closed)⟩
noncomputable def c4670M : Machine 4 := unpackMachine4 4225783497
noncomputable def c4670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3403103c70f1f0f0cfc00c0c3030f3cfc
noncomputable def c4670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cff2ffcbc03c3c83f2c33703203cb3f2
noncomputable def c4670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4670tl c4670tr
noncomputable def c4670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4670t⟩
theorem c4670tl_closed : every (GhostNGram.checkLocal c4670M c4670S 1) c4670tl.values = true := by
  decide +kernel
theorem c4670tr_closed : every (GhostNGram.checkLocal c4670M c4670S 1) c4670tr.values = true := by
  decide +kernel
theorem c4670t_closed : every (GhostNGram.checkLocal c4670M c4670S 1) c4670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4670tl c4670tr (by decide +kernel) c4670tl_closed c4670tr_closed
noncomputable def c4670 : VerifiedNonhalting4 := ⟨c4670M,
  GhostNGram.check_neverHalts c4670M c4670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4670t_closed)⟩
noncomputable def c4671M : Machine 4 := unpackMachine4 4289783497
noncomputable def c4671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df0370f1c0c40f10034cfcf3f0c3c00c0c30f0f0031
noncomputable def c4671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0fcfc8ff2ffc8cf2f3c80f2c337032c3c83f2
noncomputable def c4671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4671tl c4671tr
noncomputable def c4671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4671t⟩
theorem c4671tl_closed : every (GhostNGram.checkLocal c4671M c4671S 1) c4671tl.values = true := by
  decide +kernel
theorem c4671tr_closed : every (GhostNGram.checkLocal c4671M c4671S 1) c4671tr.values = true := by
  decide +kernel
theorem c4671t_closed : every (GhostNGram.checkLocal c4671M c4671S 1) c4671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4671tl c4671tr (by decide +kernel) c4671tl_closed c4671tr_closed
noncomputable def c4671 : VerifiedNonhalting4 := ⟨c4671M,
  GhostNGram.check_neverHalts c4671M c4671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4671t_closed)⟩
noncomputable def c4672M : Machine 4 := unpackMachine4 4417783497
noncomputable def c4672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d33f3cfc00c0c3030f0031
noncomputable def c4672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fff2f00cc0f0fcb3f2c0c80f2c3c8ff2
noncomputable def c4672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4672tl c4672tr
noncomputable def c4672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4672t⟩
theorem c4672tl_closed : every (GhostNGram.checkLocal c4672M c4672S 1) c4672tl.values = true := by
  decide +kernel
theorem c4672tr_closed : every (GhostNGram.checkLocal c4672M c4672S 1) c4672tr.values = true := by
  decide +kernel
theorem c4672t_closed : every (GhostNGram.checkLocal c4672M c4672S 1) c4672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4672tl c4672tr (by decide +kernel) c4672tl_closed c4672tr_closed
noncomputable def c4672 : VerifiedNonhalting4 := ⟨c4672M,
  GhostNGram.check_neverHalts c4672M c4672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4672t_closed)⟩
noncomputable def c4673M : Machine 4 := unpackMachine4 4545783497
noncomputable def c4673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cfcf3f3c3000c0c3030f0031
noncomputable def c4673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03f3f23fcbff203cb0f23337ccdc0c83f2
noncomputable def c4673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4673tl c4673tr
noncomputable def c4673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4673t⟩
theorem c4673tl_closed : every (GhostNGram.checkLocal c4673M c4673S 1) c4673tl.values = true := by
  decide +kernel
theorem c4673tr_closed : every (GhostNGram.checkLocal c4673M c4673S 1) c4673tr.values = true := by
  decide +kernel
theorem c4673t_closed : every (GhostNGram.checkLocal c4673M c4673S 1) c4673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4673tl c4673tr (by decide +kernel) c4673tl_closed c4673tr_closed
noncomputable def c4673 : VerifiedNonhalting4 := ⟨c4673M,
  GhostNGram.check_neverHalts c4673M c4673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4673t_closed)⟩
noncomputable def c4674M : Machine 4 := unpackMachine4 4673783497
noncomputable def c4674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cfcf3f3c3000c0c3030f0031
noncomputable def c4674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0fcfc8ff2ffc80f2c3cb0323337ccdf0c83f2
noncomputable def c4674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4674tl c4674tr
noncomputable def c4674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4674t⟩
theorem c4674tl_closed : every (GhostNGram.checkLocal c4674M c4674S 1) c4674tl.values = true := by
  decide +kernel
theorem c4674tr_closed : every (GhostNGram.checkLocal c4674M c4674S 1) c4674tr.values = true := by
  decide +kernel
theorem c4674t_closed : every (GhostNGram.checkLocal c4674M c4674S 1) c4674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4674tl c4674tr (by decide +kernel) c4674tl_closed c4674tr_closed
noncomputable def c4674 : VerifiedNonhalting4 := ⟨c4674M,
  GhostNGram.check_neverHalts c4674M c4674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4674t_closed)⟩
noncomputable def c4675M : Machine 4 := unpackMachine4 4737783497
noncomputable def c4675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d33f3cfc00c0c3030f0031
noncomputable def c4675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcbff2f0cc3f2c0c80f2c3cb3f2
noncomputable def c4675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4675tl c4675tr
noncomputable def c4675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4675t⟩
theorem c4675tl_closed : every (GhostNGram.checkLocal c4675M c4675S 1) c4675tl.values = true := by
  decide +kernel
theorem c4675tr_closed : every (GhostNGram.checkLocal c4675M c4675S 1) c4675tr.values = true := by
  decide +kernel
theorem c4675t_closed : every (GhostNGram.checkLocal c4675M c4675S 1) c4675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4675tl c4675tr (by decide +kernel) c4675tl_closed c4675tr_closed
noncomputable def c4675 : VerifiedNonhalting4 := ⟨c4675M,
  GhostNGram.check_neverHalts c4675M c4675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4675t_closed)⟩
noncomputable def c4676M : Machine 4 := unpackMachine4 4865783497
noncomputable def c4676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d33f3cfc00c0c3030f0031
noncomputable def c4676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcbff2f0cc3f2c0c80f2c3cb3f2
noncomputable def c4676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4676tl c4676tr
noncomputable def c4676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4676t⟩
theorem c4676tl_closed : every (GhostNGram.checkLocal c4676M c4676S 1) c4676tl.values = true := by
  decide +kernel
theorem c4676tr_closed : every (GhostNGram.checkLocal c4676M c4676S 1) c4676tr.values = true := by
  decide +kernel
theorem c4676t_closed : every (GhostNGram.checkLocal c4676M c4676S 1) c4676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4676tl c4676tr (by decide +kernel) c4676tl_closed c4676tr_closed
noncomputable def c4676 : VerifiedNonhalting4 := ⟨c4676M,
  GhostNGram.check_neverHalts c4676M c4676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4676t_closed)⟩
noncomputable def c4677M : Machine 4 := unpackMachine4 4929783497
noncomputable def c4677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d03340f1c3c400d33f3cfc00c0c3030f0031
noncomputable def c4677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03f3f23fcbff203cb0f23337ccdc0c83f2
noncomputable def c4677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4677tl c4677tr
noncomputable def c4677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4677t⟩
theorem c4677tl_closed : every (GhostNGram.checkLocal c4677M c4677S 1) c4677tl.values = true := by
  decide +kernel
theorem c4677tr_closed : every (GhostNGram.checkLocal c4677M c4677S 1) c4677tr.values = true := by
  decide +kernel
theorem c4677t_closed : every (GhostNGram.checkLocal c4677M c4677S 1) c4677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4677tl c4677tr (by decide +kernel) c4677tl_closed c4677tr_closed
noncomputable def c4677 : VerifiedNonhalting4 := ⟨c4677M,
  GhostNGram.check_neverHalts c4677M c4677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4677t_closed)⟩
noncomputable def c4678M : Machine 4 := unpackMachine4 3844991497
noncomputable def c4678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fffc800ecfcb0320fc8ff203340f1c3c4cfc00c0c30f3f30cd
noncomputable def c4678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4678t⟩
theorem c4678t_closed : every (GhostNGram.checkLocal c4678M c4678S 1) c4678t.values = true := by
  decide +kernel
noncomputable def c4678 : VerifiedNonhalting4 := ⟨c4678M,
  GhostNGram.check_neverHalts c4678M c4678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4678t_closed)⟩
noncomputable def c4679M : Machine 4 := unpackMachine4 3851391497
noncomputable def c4679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fff2003b3f2c0c83f23fcb0cdc3c40cdf3f003030c0cfc03c4032
noncomputable def c4679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4679t⟩
theorem c4679t_closed : every (GhostNGram.checkLocal c4679M c4679S 1) c4679t.values = true := by
  decide +kernel
noncomputable def c4679 : VerifiedNonhalting4 := ⟨c4679M,
  GhostNGram.check_neverHalts c4679M c4679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4679t_closed)⟩
noncomputable def c4680M : Machine 4 := unpackMachine4 3867391497
noncomputable def c4680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fff2003b3f2c0c83f23fcb0cdc3c40cdf3f003030c0cfc03c4032
noncomputable def c4680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4680t⟩
theorem c4680t_closed : every (GhostNGram.checkLocal c4680M c4680S 1) c4680t.values = true := by
  decide +kernel
noncomputable def c4680 : VerifiedNonhalting4 := ⟨c4680M,
  GhostNGram.check_neverHalts c4680M c4680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4680t_closed)⟩
noncomputable def c4681M : Machine 4 := unpackMachine4 3876991497
noncomputable def c4681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fffc803ecfcb0320fc8ff203340f1c3c4cfc00c0c30f3f30cd
noncomputable def c4681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4681t⟩
theorem c4681t_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681t.values = true := by
  decide +kernel
noncomputable def c4681 : VerifiedNonhalting4 := ⟨c4681M,
  GhostNGram.check_neverHalts c4681M c4681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4681t_closed)⟩
noncomputable def c4682M : Machine 4 := unpackMachine4 3880191497
noncomputable def c4682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f13037cfc00c0c3033f0c31
noncomputable def c4682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00f80fec3f8ff2c0c83f2cfcbff2
noncomputable def c4682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4682tl c4682tr
noncomputable def c4682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4682t⟩
theorem c4682tl_closed : every (GhostNGram.checkLocal c4682M c4682S 1) c4682tl.values = true := by
  decide +kernel
theorem c4682tr_closed : every (GhostNGram.checkLocal c4682M c4682S 1) c4682tr.values = true := by
  decide +kernel
theorem c4682t_closed : every (GhostNGram.checkLocal c4682M c4682S 1) c4682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4682tl c4682tr (by decide +kernel) c4682tl_closed c4682tr_closed
noncomputable def c4682 : VerifiedNonhalting4 := ⟨c4682M,
  GhostNGram.check_neverHalts c4682M c4682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4682t_closed)⟩
noncomputable def c4683M : Machine 4 := unpackMachine4 3883391497
noncomputable def c4683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd33f3cfc00c0c30f0c00f1
noncomputable def c4683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffc803ec0fb3f2c0c8c320fc8ff2
noncomputable def c4683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4683tl c4683tr
noncomputable def c4683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4683t⟩
theorem c4683tl_closed : every (GhostNGram.checkLocal c4683M c4683S 1) c4683tl.values = true := by
  decide +kernel
theorem c4683tr_closed : every (GhostNGram.checkLocal c4683M c4683S 1) c4683tr.values = true := by
  decide +kernel
theorem c4683t_closed : every (GhostNGram.checkLocal c4683M c4683S 1) c4683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4683tl c4683tr (by decide +kernel) c4683tl_closed c4683tr_closed
noncomputable def c4683 : VerifiedNonhalting4 := ⟨c4683M,
  GhostNGram.check_neverHalts c4683M c4683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4683t_closed)⟩
noncomputable def c4684M : Machine 4 := unpackMachine4 3892991497
noncomputable def c4684tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff033f03f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c4684tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff103343f1cfc4ff1fff00f10ff33fc3ff30f1
noncomputable def c4684tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c4684tll c4684tlr
noncomputable def c4684trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fb3f23fcbff2ff370320f373cd3f343f2
noncomputable def c4684trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf3ffbffec3f83fecffbc0f
noncomputable def c4684tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c4684trl c4684trr
noncomputable def c4684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4684tl c4684tr
noncomputable def c4684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4684t⟩
theorem c4684tll_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684tll.values = true := by
  decide +kernel
theorem c4684tlr_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684tlr.values = true := by
  decide +kernel
theorem c4684tl_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c4684tll c4684tlr (by decide +kernel) c4684tll_closed c4684tlr_closed
theorem c4684trl_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684trl.values = true := by
  decide +kernel
theorem c4684trr_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684trr.values = true := by
  decide +kernel
theorem c4684tr_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c4684trl c4684trr (by decide +kernel) c4684trl_closed c4684trr_closed
theorem c4684t_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4684tl c4684tr (by decide +kernel) c4684tl_closed c4684tr_closed
noncomputable def c4684 : VerifiedNonhalting4 := ⟨c4684M,
  GhostNGram.check_neverHalts c4684M c4684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4684t_closed)⟩
noncomputable def c4685M : Machine 4 := unpackMachine4 3896191497
noncomputable def c4685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fffc803ecfcb0320fc8ff203340f1c3c4cfc00c0c30f3f30cd
noncomputable def c4685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4685t⟩
theorem c4685t_closed : every (GhostNGram.checkLocal c4685M c4685S 1) c4685t.values = true := by
  decide +kernel
noncomputable def c4685 : VerifiedNonhalting4 := ⟨c4685M,
  GhostNGram.check_neverHalts c4685M c4685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4685t_closed)⟩
noncomputable def c4686M : Machine 4 := unpackMachine4 3841799497
noncomputable def c4686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fff2003f3f2c0c83f23fcb0cdc3c40cdf3f003030c0cfc03c4032
noncomputable def c4686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4686t⟩
theorem c4686t_closed : every (GhostNGram.checkLocal c4686M c4686S 1) c4686t.values = true := by
  decide +kernel
noncomputable def c4686 : VerifiedNonhalting4 := ⟨c4686M,
  GhostNGram.check_neverHalts c4686M c4686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4686t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
