import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c614M : Machine 4 := unpackMachine4 730299277
noncomputable def c614tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1a3a7ce7a22c880039e801a33d3e7a006880739e805b239e9f4016cbe7a7d000000000601464800018001a2000143016cce7a7d0
noncomputable def c614tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd160073d45000139ea8662a30003d2501a239ea8c4d15007aa1901a2f9ce7a0068ce739e80000000c8040003e7aa19
noncomputable def c614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28066658792) c614tll c614tlr
noncomputable def c614trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1aa72c6800000643020000fd50c080004f543020001a7ea96400b4f4fd65000c39cf5140033e73d45000d39cf514d150000302
noncomputable def c614trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb4f54cf3000c39ea34c0033e7a8d3000d39ea34cd16007a8d3000d3d5391a2a30000483000c000e24c00369fa8d3
noncomputable def c614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28067579434) c614trl c614trr
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 916405573) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x273d3e7a1cf5a7e803d4f549ce6f9cc739e9f300e73d3c0018000), (unpackWindows 7 3 5 0x580689a2c345515180030000), c614t⟩
theorem c614tll_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tll.values = true := by
  decide +kernel
theorem c614tlr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tlr.values = true := by
  decide +kernel
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28066658792) c614tll c614tlr (by decide +kernel) c614tll_closed c614tlr_closed
theorem c614trl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614trl.values = true := by
  decide +kernel
theorem c614trr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614trr.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28067579434) c614trl c614trr (by decide +kernel) c614trl_closed c614trr_closed
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 916405573) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 733499277
noncomputable def c615tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x67caf18e0019e38c6380067c6318e0019f78c6381ec780038e0000000006014648000180019e000143006780718e0
noncomputable def c615tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcf60071c3d000178e2465ea30003c25019e38e24c4cf50078919002b1c4afa0000000320100012be08040004638919
noncomputable def c615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27886188768) c615tll c615tlr
noncomputable def c615trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x678f1262a00000190c080005f0430200011c48c080006257c55000d18c70f40035e31c3d000d2bc70f4cf50000302
noncomputable def c615trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd78e1f2c0030e387cb000d18e1f2c000625aa9b7a8c000120c0030003793000d2be1e4ccf600787cb
noncomputable def c615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 879832382) c615trl c615trr
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 820190269) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x257c5e388c7038e003c62578e252bc6f18c6311c6201c40018000), (unpackWindows 6 3 5 0x6799ec33d4f5180030000), c615t⟩
theorem c615tll_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tll.values = true := by
  decide +kernel
theorem c615tlr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tlr.values = true := by
  decide +kernel
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27886188768) c615tll c615tlr (by decide +kernel) c615tll_closed c615tlr_closed
theorem c615trl_closed : every (GhostNGram.checkLocal c615M c615S 2) c615trl.values = true := by
  decide +kernel
theorem c615trr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615trr.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 879832382) c615trl c615trr (by decide +kernel) c615trl_closed c615trr_closed
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 2) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 820190269) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 739899277
noncomputable def c616tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6880739e001b739e1f40068cf0f9d88b22000e78006d8e787d000000000601464800018001a2000143006dbe787d0
noncomputable def c616tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22a30003c25345401e28640003e78a19000139e2864000000320101a239ce780068be739e001a339ce78000061f6a19
noncomputable def c616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28154214880) c616tll c616tlr
noncomputable def c616trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ed4302000d3c3edb4d15000030200000190c080033e73c45345801cf11400361f3c45000c39cf1140034e73c45
noncomputable def c616trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x34e788d3345801e234c0030e788d3000cf9e234c003000389301a23c518a80034f14dc68a8c000120c00361f68d3
noncomputable def c616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82920194) c616trl c616trr
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28066679345) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4e787cf039e003c61f69ce6f9cc739e1f300e73c3c0018000), (unpackWindows 6 3 5 0x689a2c345515180030000), c616t⟩
theorem c616tll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tll.values = true := by
  decide +kernel
theorem c616tlr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlr.values = true := by
  decide +kernel
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28154214880) c616tll c616tlr (by decide +kernel) c616tll_closed c616tlr_closed
theorem c616trl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trl.values = true := by
  decide +kernel
theorem c616trr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trr.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82920194) c616trl c616trr (by decide +kernel) c616trl_closed c616trr_closed
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28066679345) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 743099277
noncomputable def c617tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x301c0c043ff0cffc0300ccc3c033f0000c030300c3c333f0
noncomputable def c617tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cdc0f3700c10033700cd33c043f010cc040f01c3c0400c1
noncomputable def c617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c617tll c617tlr
noncomputable def c617trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3030230c08cc020f0080302300080c0203f370fcd33f370c02
noncomputable def c617trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03cf0f3333ccc00f3c0cccc333c30fb003300ccc0f33
noncomputable def c617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c617trl c617trr
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xccc00), c617t⟩
theorem c617tll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tll.values = true := by
  decide +kernel
theorem c617tlr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlr.values = true := by
  decide +kernel
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c617tll c617tlr (by decide +kernel) c617tll_closed c617tlr_closed
theorem c617trl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trl.values = true := by
  decide +kernel
theorem c617trr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trr.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c617trl c617trr (by decide +kernel) c617trl_closed c617trr_closed
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 746299277
noncomputable def c618tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330ccccf30300c0ffc33ff0cc03330f00cfc33030000c030300c3c333f0
noncomputable def c618tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf010fc070f01fcc040f0133c043301ccc04c30100c070301f0c04f301
noncomputable def c618tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c618tlll c618tllr
noncomputable def c618tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3cd03f3703cdf033403cd30f3400cdc033400c13fc07ff01c0304c0cd
noncomputable def c618tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c023f00bcc02c3008cc020f008f002fc008c00233f37cfcdcc0080c02
noncomputable def c618tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c618tlrl c618tlrr
noncomputable def c618tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212737) c618tll c618tlr
noncomputable def c618trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff02300fb3f02fcc083f023fc083302ccc08c30200c0b0302f0c08f302
noncomputable def c618trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fe3c3fbfc3ecf0f8fc3e303f8cc3ef30f80c3e3c0fbf03ec30f83c3e
noncomputable def c618trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c618trll c618trlr
noncomputable def c618trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c0cccc033ffffb0033f00cccffecfff8f3fe30ffb33fefcff8fffe
noncomputable def c618trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff3f3fccc3f3303cfc0f3f0fcfcf33003cf0f33f0ccc0f3333ccf00f3
noncomputable def c618trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c618trrl c618trrr
noncomputable def c618tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c618trl c618trr
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261122) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c618t⟩
theorem c618tlll_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tlll.values = true := by
  decide +kernel
theorem c618tllr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tllr.values = true := by
  decide +kernel
theorem c618tll_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c618tlll c618tllr (by decide +kernel) c618tlll_closed c618tllr_closed
theorem c618tlrl_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tlrl.values = true := by
  decide +kernel
theorem c618tlrr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tlrr.values = true := by
  decide +kernel
theorem c618tlr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c618tlrl c618tlrr (by decide +kernel) c618tlrl_closed c618tlrr_closed
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212737) c618tll c618tlr (by decide +kernel) c618tll_closed c618tlr_closed
theorem c618trll_closed : every (GhostNGram.checkLocal c618M c618S 2) c618trll.values = true := by
  decide +kernel
theorem c618trlr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618trlr.values = true := by
  decide +kernel
theorem c618trl_closed : every (GhostNGram.checkLocal c618M c618S 2) c618trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c618trll c618trlr (by decide +kernel) c618trll_closed c618trlr_closed
theorem c618trrl_closed : every (GhostNGram.checkLocal c618M c618S 2) c618trrl.values = true := by
  decide +kernel
theorem c618trrr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618trrr.values = true := by
  decide +kernel
theorem c618trr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c618trrl c618trrr (by decide +kernel) c618trrl_closed c618trrr_closed
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c618trl c618trr (by decide +kernel) c618trl_closed c618trr_closed
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 2) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261122) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 749499277
noncomputable def c619tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x365e38c6360067c6318d8019e01c6360d9780718d8019e38c6360067c6368d0019f68da340067800050c000000006014648000180019e38da341ec780038d8
noncomputable def c619tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ea30003b25019e38da4c4cf50076919000118da4640005a36919365f1b463600000003201019f68c6360d97da318d8019f1b4636000046d4919
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 934094772440) c619tll c619tlr
noncomputable def c619trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16a48c0800046d2302000d18da994cf5000030200000190c080035a31b3d01b368c6cf40034631b3d000c38c6cf406c8e31b3d01b318c6cf400346d1b3d
noncomputable def c619trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x35a367cb01b368d9f2c06c8e367cb000d18d9f2c06cc6367cb000d1b51f2ccf600767cb000d1b4b2f9ea30000483000c000de4c0030e367cb
noncomputable def c619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27798611498) c619trl c619trr
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890669308733) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb46d18d871b00768da91b46d18c6311c6201c40018000), (unpackWindows 7 3 5 0x36406799ec33d4f5180030000), c619t⟩
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tll.values = true := by
  decide +kernel
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlr.values = true := by
  decide +kernel
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 934094772440) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619trl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trl.values = true := by
  decide +kernel
theorem c619trr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trr.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27798611498) c619trl c619trr (by decide +kernel) c619trl_closed c619trr_closed
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890669308733) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 755899277
noncomputable def c620tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1a396ce7a22e880039e801a36cb67a006880739e80001ab76a60068ead96a800000000601464800018001a20001430068eadd554
noncomputable def c620tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1a239eace4000367ab19000139eac662a30003d2500016ed4804d15007ab1901a2d9ce7a0068ce739e80000000c80400065bab19
noncomputable def c620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28066658792) c620tll c620tlr
noncomputable def c620trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13d58c0800000643020001da90c080003756302000cd9cf5140034e73d45345c01cf51400365b3d45000c39cf514d150000302
noncomputable def c620trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd39ea36c00365ba8db000c39ea36c003367a8db000c000e24c0035bb5893000d3d5bb18d154f56cf68a8c000120cd17007a8db
noncomputable def c620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28067587882) c620trl c620trr
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 900914501) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x6add9cf4d9e873d65ba00f5ab667ab5bb59ce6d9cc739e5b300e76cb40018000), (unpackWindows 6 3 5 0x689a2e345515180030000), c620t⟩
theorem c620tll_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tll.values = true := by
  decide +kernel
theorem c620tlr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tlr.values = true := by
  decide +kernel
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28066658792) c620tll c620tlr (by decide +kernel) c620tll_closed c620tlr_closed
theorem c620trl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trl.values = true := by
  decide +kernel
theorem c620trr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trr.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28067587882) c620trl c620trr (by decide +kernel) c620trl_closed c620trr_closed
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 900914501) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 704707277
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f33c08302cc08033c3370c10334c0c00c0c300307002
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 9664715277
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1b8c6c95ea30003b25000118c6c940000003201002b1b6e360067c636de000011b62464004ee318d8001238c6360004c6318d87aaa000e360000000018051920000600067800050c33da01c6360004db718d8
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x346d87cb019e38d9aac0034636c3f33d401daa6c0006e36483000c000de4c0005b76a9b7a8c000120c000006430200016c48c080005b71b55000d1b6ecf4cf50071b5533d40000c080004636483
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27797953333) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x236dc6d88c6d6dc7718c6311c6201c40018000), (unpackWindows 5 3 5 0xcf33d4f5180030000), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27797953333) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 10944715277
noncomputable def c623tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0f3f00ffc33ff0cc3c033f0000c030300c3c333f0
noncomputable def c623tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fcdc0f34c3cd03f3700cd0030700c10033403cd
noncomputable def c623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c623tll c623tlr
noncomputable def c623trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf030230c0b0033c3008cc020ff34c002030080302
noncomputable def c623trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0f003cf00f303c3ccf3330ccc0f33c3ccc3f33
noncomputable def c623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c623trl c623trr
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xccc00), c623t⟩
theorem c623tll_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tll.values = true := by
  decide +kernel
theorem c623tlr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tlr.values = true := by
  decide +kernel
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c623tll c623tlr (by decide +kernel) c623tll_closed c623tlr_closed
theorem c623trl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trl.values = true := by
  decide +kernel
theorem c623trr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trr.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c623trl c623trr (by decide +kernel) c623trl_closed c623trr_closed
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 12224715277
noncomputable def c624tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff03cfc03ff00cfc33cf03f3c333f03c3c030f0cc3c03f30000c03030cfcc03cf0
noncomputable def c624tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf340fcdc0f34cccd00f34c3cd0333400cdc033400c10c0303f0cc03070ccd
noncomputable def c624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c624tll c624tlr
noncomputable def c624trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33300ccf0333c30cf0033030cccc3330f0b030230c08c00233f343fcd00c08cfc2
noncomputable def c624trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f3f0fcfc033c0f0fc3c3f0ccf033cc00f3c03cccf3303ccf0f330fccf0cf3
noncomputable def c624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c624trl c624trr
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xccc00), c624t⟩
theorem c624tll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tll.values = true := by
  decide +kernel
theorem c624tlr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlr.values = true := by
  decide +kernel
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c624tll c624tlr (by decide +kernel) c624tll_closed c624tlr_closed
theorem c624trl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trl.values = true := by
  decide +kernel
theorem c624trr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trr.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c624trl c624trr (by decide +kernel) c624trl_closed c624trr_closed
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 14784715277
noncomputable def c625tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc0f3f00ffc330f0000c030300c3c033f0
noncomputable def c625tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd00f3703cd30f3400cd0c03000c1c030700cd
noncomputable def c625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c625tll c625tlr
noncomputable def c625trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033330c0b003300ccc030233f343fcd3000b0302
noncomputable def c625trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cff00f303cfc3f3303ccf0f3333ccc00f3
noncomputable def c625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c625trl c625trr
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xccc00), c625t⟩
theorem c625tll_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tll.values = true := by
  decide +kernel
theorem c625tlr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tlr.values = true := by
  decide +kernel
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c625tll c625tlr (by decide +kernel) c625tll_closed c625tlr_closed
theorem c625trl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trl.values = true := by
  decide +kernel
theorem c625trr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trr.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c625trl c625trr (by decide +kernel) c625trl_closed c625trr_closed
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 23744715277
noncomputable def c626tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0f3f00ffc33ff0cc3c033f0000c030300c3c333f0
noncomputable def c626tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fcdc0f34c3cd03f3700cd0030700c10033403cd
noncomputable def c626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c626tll c626tlr
noncomputable def c626trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0cc23330b0033c0c08c3020ff34c00200c080cc2
noncomputable def c626trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3f003cf00f303cfccf3330ccc0f33c3ccc3f33
noncomputable def c626tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c626trl c626trr
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xccc00), c626t⟩
theorem c626tll_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tll.values = true := by
  decide +kernel
theorem c626tlr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tlr.values = true := by
  decide +kernel
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c626tll c626tlr (by decide +kernel) c626tll_closed c626tlr_closed
theorem c626trl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trl.values = true := by
  decide +kernel
theorem c626trr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trr.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c626trl c626trr (by decide +kernel) c626trl_closed c626trr_closed
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 704731277
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f33c08302cc08033c3f70c103f4c0c00c0c300307002
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 707939277
noncomputable def c628tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc0030c0c03300f000c303030c03f0
noncomputable def c628tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0f073c130f70c13f33c010304cc1
noncomputable def c628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c628tll c628tlr
noncomputable def c628trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e003b00e303b302000b0020c08f02
noncomputable def c628trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcf3ce033b0ce0f38033
noncomputable def c628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c628trl c628trr
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c628t⟩
theorem c628tll_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tll.values = true := by
  decide +kernel
theorem c628tlr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tlr.values = true := by
  decide +kernel
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c628tll c628tlr (by decide +kernel) c628tll_closed c628tlr_closed
theorem c628trl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628trl.values = true := by
  decide +kernel
theorem c628trr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628trr.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c628trl c628trr (by decide +kernel) c628trl_closed c628trr_closed
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 711139277
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c130f40fdc007c0100c0c3030300c1
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc08c0e
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 714339277
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70c130f7c0100c0c3030300c1
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303ccf02c008302cc08c0e
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 717539277
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc304c3d03f7c0100c0c3030300c1
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0e0c0b3023c08033
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 723939277
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c304c3dc030c0c00c0c300033c01
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3303803303cf302000b0020c08f02
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 727139277
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d03f403d03070c1c0f70013004c0c00c0c300007c01
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cc033c038c0ec0cf3023c08c02000b0020c0800e
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 730339277
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c008c3d03f70fdf0040c100c0c3030330c1
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3003b00e0c0b3023c08c0e
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 739939277
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70c130f7c3d3033c0100c0c30f0c00c1
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccc3ef0f8033cc08f02f3f70020c0bf02
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 743139277
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70c130f7c0100c0c3030300c1
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303ccf02c008302cc08c3e
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 746339277
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008c3d03f70fdf0040c100c0c3030330c1
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3fc08c3e0c0b3023c0bc3e
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 749539277
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f7c010307c3000c0c3030330c1
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cfc3e00cfc333c0bf02c008302cc08c3e
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 755939277
noncomputable def c639tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1541901284f585508c049b58d1541500484a3c54a1801213d61541500484f280000000000c00a18900000300006540000283154190126d634
noncomputable def c639tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1541901284d3d19528484f706552860000e3255508c012134f4a1a300000d0d54a18011b5a3068cd000004010000000031006335f00001211
noncomputable def c639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 373984296718168) c639tll c639tlr
noncomputable def c639trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa1a300011b3619528000018080000003106020065613dc40a9064d00049f8519540484f8d5465504a13d9654233400047e1465504a13d98d
noncomputable def c639trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x19540484f55cd528600000903000180003544d08cd00049b7e41958001285b908d60004a16e4193400126df9054a00012186
noncomputable def c639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 177665617240430) c639trl c639trr
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 443511207891529) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x4a10048400121213c00040000c0000), (unpackWindows 12 3 6 0x5508ca1a355065541500654655042335064d195295286000180000), c639t⟩
theorem c639tll_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tll.values = true := by
  decide +kernel
theorem c639tlr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tlr.values = true := by
  decide +kernel
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 373984296718168) c639tll c639tlr (by decide +kernel) c639tll_closed c639tlr_closed
theorem c639trl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639trl.values = true := by
  decide +kernel
theorem c639trr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639trr.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 177665617240430) c639trl c639trr (by decide +kernel) c639trl_closed c639trr_closed
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 443511207891529) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 759139277
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70c130f7c0100c0c3030300c1
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303ccf02c008302cc08c3e
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 707947277
noncomputable def c641tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc0030c0c03300f000c303030c03f0
noncomputable def c641tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f73c103f4cc13f300c1c3043c1
noncomputable def c641tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c641tll c641tlr
noncomputable def c641trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330ec038c0e0c38f02c008302cc0800e
noncomputable def c641trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcc033c3383cecf380f3
noncomputable def c641tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c641trl c641trr
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c641t⟩
theorem c641tll_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tll.values = true := by
  decide +kernel
theorem c641tlr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tlr.values = true := by
  decide +kernel
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c641tll c641tlr (by decide +kernel) c641tll_closed c641tlr_closed
theorem c641trl_closed : every (GhostNGram.checkLocal c641M c641S 1) c641trl.values = true := by
  decide +kernel
theorem c641trr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641trr.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c641trl c641trr (by decide +kernel) c641trl_closed c641trr_closed
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 711147277
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3040fdc3f700100c0c3030300c1
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0e0c0b3023c08033
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 714347277
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f300cc0f33c08302cc08c0ec3f70c103f4c0c00c0c300307002
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 717547277
noncomputable def c644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccc0ecc08f0200cf00203f70fd030403030c0c0cc304302
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c644t⟩
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  decide +kernel
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 723947277
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f700c00c0c300030c0c
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303ccf02c008302cc08c0e
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 727147277
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f40c100c0c3030330c1
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc08c0e
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 730347277
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0fd000b00203070c100c0c3030300fd
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cf00ecc08f020038c0e
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 739947277
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd30300c100c0c30f0c30c1
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f0f803303cff020c0b3023c08c3e
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 743147277
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03303ccf020c0b30230fb0fdc3040fdf00403030c0c0c0307002
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 746347277
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203f70fdc0080c100c0c3030330c1
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc3ecc08f02fc08033
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 749547277
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd30300c100c0c30f0c30c1
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033f0cc0f3fc08c3e0c0b3023c0bc3e
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 755947277
noncomputable def c652tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x69e37b7a89c278dedea0069bf1b7a801a60dedea2709837b7a80000fc7ee60069801b7a800000000601464800018001a60001432709801b7a8
noncomputable def c652tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a8c006df42709e37b53c01a7bded4f2709ef7b53c01a60ded4f2709837b53c9c27bdedea0069801b53c9c26006d4f0069e37b53c
noncomputable def c652tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28436838312) c652tlll c652tllr
noncomputable def c652tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x36f6da7434e1bdb69d0003036da7434e00db69d0003636da7434e1bdedf40069bf1f55c34e00dedf40003637b7d0000dbdedf426a3000da74
noncomputable def c652tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x34e1bdbfb34d38036fecd000d8dbfb340036f6fecd9a8c000fa94069ef6fc4100018fdc804d35036fc190001bdbf064003036fecd
noncomputable def c652tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c652tlrl c652tlrr
noncomputable def c652tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 808957904) c652tll c652tlr
noncomputable def c652trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6a037bdb69c280def6d806a001bdb69c28006f6d806a3f1bdb651ba0001a38069edf882a00000190c080007ee43020001b7e0c0946a0000db6
noncomputable def c652trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9c3b8dedaf806e837b6be9c3a0dedaf806ee37b6be01ba006dafa70e801b6be9c298def6d806a6f7bdb69c29bdef6d806ebf1b6be
noncomputable def c652trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28558474678) c652trll c652trlr
noncomputable def c652trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2135037bdee34d58def7b8d353f1bdee84d4fc6f7b8d35037bdee84d400037b8d35001bdee9c3bbdedaf80036df8fce34d400037ba135001bdee
noncomputable def c652trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x34e1bdbe78c003036f9e334e00dbe78c0036f6f9e39a8c000120c003000399334d5bdef7ba1356f7bdee34d5b7e37f800363f7993
noncomputable def c652trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2282074127854) c652trrl c652trrr
noncomputable def c652tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29779015358) c652trl c652trr
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 907580277506) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7e3fbdef1bd837b7e36006f6fc63f7dede0dbc0018000), (unpackWindows 7 3 5 0x1384c0699a7034d535180030000), c652t⟩
theorem c652tlll_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tlll.values = true := by
  decide +kernel
theorem c652tllr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tllr.values = true := by
  decide +kernel
theorem c652tll_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28436838312) c652tlll c652tllr (by decide +kernel) c652tlll_closed c652tllr_closed
theorem c652tlrl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tlrl.values = true := by
  decide +kernel
theorem c652tlrr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tlrr.values = true := by
  decide +kernel
theorem c652tlr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c652tlrl c652tlrr (by decide +kernel) c652tlrl_closed c652tlrr_closed
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 808957904) c652tll c652tlr (by decide +kernel) c652tll_closed c652tlr_closed
theorem c652trll_closed : every (GhostNGram.checkLocal c652M c652S 2) c652trll.values = true := by
  decide +kernel
theorem c652trlr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652trlr.values = true := by
  decide +kernel
theorem c652trl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28558474678) c652trll c652trlr (by decide +kernel) c652trll_closed c652trlr_closed
theorem c652trrl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652trrl.values = true := by
  decide +kernel
theorem c652trrr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652trrr.values = true := by
  decide +kernel
theorem c652trr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2282074127854) c652trrl c652trrr (by decide +kernel) c652trrl_closed c652trrr_closed
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29779015358) c652trl c652trr (by decide +kernel) c652trl_closed c652trr_closed
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 2) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 907580277506) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 759147277
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f300cc0f33c08302cc08c3ec3f70c103f4c0c00c0c300307002
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 3264755277
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3040fdc3f700100c0c3030300c1
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f3c3cc0330c0b3023c0b033
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 4544755277
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f03cf0f33c08302cc08033c3f70c103f4c0c00c0c300307002
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 5824755277
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0f3c3cc033cc08f02c0cf00203f70fd030403030c0c0cc304302
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 8384755277
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f700c00c0c300030c0c
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f3c3ccf02c008302cc08033
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 9664755277
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f7c3dc0f4c3d03f40c1c307c3000c0c30303003d
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0cc0f3c3cff0200cf302c0083023c08c33
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 12224755277
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30020c080fdc3f4cfd30300c100c0c30f0c30c1
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0f30cc0f33c08033c0cf0f3
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 14784755277
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd30300c100c0c30f0c30c1
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03cf0f330fff020c0b3023c08033
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 17344755277
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203f70fdc0080c100c0c3030330c1
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3cc033cc08f02fc0b033
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 18624755277
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd30300c100c0c30f0c30c1
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0f3c3ccc3ffc080330c0b3023c0bc33
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 22464755277
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f03cf0f33c08302cc08033c3f70c103f4c0c00c0c300307002
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 707971277
noncomputable def c664tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3fc000c30303f000c0c3003c33f0
noncomputable def c664tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdcf04fc103f70c10f30fcc03043c1
noncomputable def c664tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c664tll c664tlr
noncomputable def c664trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e3c0800ec038302cff4002c00b302
noncomputable def c664trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcf3ce033b0ce0f38033
noncomputable def c664tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c664trl c664trr
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c664t⟩
theorem c664tll_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tll.values = true := by
  decide +kernel
theorem c664tlr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tlr.values = true := by
  decide +kernel
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c664tll c664tlr (by decide +kernel) c664tll_closed c664tlr_closed
theorem c664trl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664trl.values = true := by
  decide +kernel
theorem c664trr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664trr.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c664trl c664trr (by decide +kernel) c664trl_closed c664trr_closed
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 711171277
noncomputable def c665tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccccfc0ff030330f000c0c3003c03f0
noncomputable def c665tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4fc100f43c100040c1c3073c1
noncomputable def c665tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c665tll c665tlr
noncomputable def c665trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03b3023c0b0020ff73fd0008302
noncomputable def c665trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcc033cc3b0cecf380f3
noncomputable def c665tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c665trl c665trr
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c665t⟩
theorem c665tll_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tll.values = true := by
  decide +kernel
theorem c665tlr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tlr.values = true := by
  decide +kernel
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c665tll c665tlr (by decide +kernel) c665tll_closed c665tlr_closed
theorem c665trl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665trl.values = true := by
  decide +kernel
theorem c665trr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665trr.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c665trl c665trr (by decide +kernel) c665trl_closed c665trr_closed
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 723971277
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x688f357290000ed548062a30003ca5345526e6b61568c9b955401a35769550000000320155a326c9aa000055daa9855a201c9aa0068800050c000000006014648000180345401e6a615688079554
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22ab37358bb000ced5624e2ab0f358bb8a8c000120ed15364d96634559abada80030003893b454000e5980006aa4302000d9abb518d1500003028aac39373162ab364dcc500000190c0ad150e4d966
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28109395753) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x55da937201e5daab7351e6b26c803966ae6c9a39340018000), (unpackWindows 7 3 5 0x1155956880d1345515180030000), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 2) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28109395753) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 727171277
noncomputable def c667tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x67de0cbe8019e01e5530067b2f954c019e3832fa0cf50079998000000006014648000180019e000143000032f9998
noncomputable def c667tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19e3ccd8a40678070629019ecbc18a40004d9aa190000000c8040005f332010001066a865ea30003ca5
noncomputable def c667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27890469864) c667tll c667tlr
noncomputable def c667trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd99b34f80030e0cd3e000d78334f80006664302000d365f2f4cf5000030200000190c080003354302
noncomputable def c667trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd3669f4c0035f33793000d0669f4c003000379333d5065e198cf54d978667a8c000120c0030f33793
noncomputable def c667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890400421990) c667trl c667trr
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874085565) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1366a0cd32f900f3365e0cbdf331e66cbc0038666cbc1838300018000), (unpackWindows 5 3 5 0xcf33d4f5180030000), c667t⟩
theorem c667tll_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tll.values = true := by
  decide +kernel
theorem c667tlr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tlr.values = true := by
  decide +kernel
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27890469864) c667tll c667tlr (by decide +kernel) c667tll_closed c667tlr_closed
theorem c667trl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667trl.values = true := by
  decide +kernel
theorem c667trr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667trr.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890400421990) c667trl c667trr (by decide +kernel) c667trl_closed c667trr_closed
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 2) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874085565) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 730371277
noncomputable def c668tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff030fc033f0ccfc003f0000c03030cc0c303f0
noncomputable def c668tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3030cccc330300c33fc03ff0cffc3300c
noncomputable def c668tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200688) c668tlll c668tllr
noncomputable def c668tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff070fc133f0700c10ff333fcc003040fc1
noncomputable def c668tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc008cffd300080ffd003f700fd303f70ffd
noncomputable def c668tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c668tlrl c668tlrr
noncomputable def c668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c668tll c668tlr
noncomputable def c668trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330200c0b030230c083c020300b0c023300b3c02
noncomputable def c668trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c38c00e03c383f0203c0b0f0233c0b3f02
noncomputable def c668trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c668trll c668trlr
noncomputable def c668trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccc0f33c3ccf003330338c3ce33f38c033
noncomputable def c668trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fcc0ff3c3fcf03f3c03ccc0f300fccc3f3
noncomputable def c668trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c668trrl c668trrr
noncomputable def c668tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c668trl c668trr
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 5 3 2 0x330ccc00), c668t⟩
theorem c668tlll_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tlll.values = true := by
  decide +kernel
theorem c668tllr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tllr.values = true := by
  decide +kernel
theorem c668tll_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200688) c668tlll c668tllr (by decide +kernel) c668tlll_closed c668tllr_closed
theorem c668tlrl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tlrl.values = true := by
  decide +kernel
theorem c668tlrr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tlrr.values = true := by
  decide +kernel
theorem c668tlr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c668tlrl c668tlrr (by decide +kernel) c668tlrl_closed c668tlrr_closed
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c668tll c668tlr (by decide +kernel) c668tll_closed c668tlr_closed
theorem c668trll_closed : every (GhostNGram.checkLocal c668M c668S 2) c668trll.values = true := by
  decide +kernel
theorem c668trlr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668trlr.values = true := by
  decide +kernel
theorem c668trl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c668trll c668trlr (by decide +kernel) c668trll_closed c668trlr_closed
theorem c668trrl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668trrl.values = true := by
  decide +kernel
theorem c668trrr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668trrr.values = true := by
  decide +kernel
theorem c668trr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c668trrl c668trrr (by decide +kernel) c668trrl_closed c668trrr_closed
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c668trl c668trr (by decide +kernel) c668trl_closed c668trr_closed
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 2) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 733571277
noncomputable def c669tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x345f56673200678f39cc8345e000f3200030f3dd44000d9cf75100678079cc8345401f6a60068b33d50c01a39cf5430000333d18000000000601464800018001a20001430000673da98
noncomputable def c669tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a23ed58a40688079ebd00019ed4804000000320100019e8c8062a30003ea501a39cf5550068807d55401a2ccf5550067e739cc8019ecce7320d17b339cc8345f9ce732000bf6accf8
noncomputable def c669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 899677396168) c669tll c669tlr
noncomputable def c669trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x34543ce65d806d0f3997601b401e65d800376acf463454000e5d8d1555999760001d190c08d15000030200000190c08068e739ebd01a2cce7af40036739ebd00015667b7400076a4302
noncomputable def c669trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc3cc9fac00367327eb01a2ccc9eac000559eb9b01a201c9eac068e7327ab000c3ed624c0030003893000d9e8e24c06d673997601b4cce65d8d1567399768a8c000120c00367b5893
noncomputable def c669tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 899044055414) c669trl c669trr
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 821272253) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x339eb33d00fb9ce599c8f39ab3201e73da8fb5ed599e8c0018000), (unpackWindows 5 3 5 0xd1345515180030000), c669t⟩
theorem c669tll_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tll.values = true := by
  decide +kernel
theorem c669tlr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tlr.values = true := by
  decide +kernel
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 899677396168) c669tll c669tlr (by decide +kernel) c669tll_closed c669tlr_closed
theorem c669trl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trl.values = true := by
  decide +kernel
theorem c669trr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trr.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 899044055414) c669trl c669trr (by decide +kernel) c669trl_closed c669trr_closed
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 2) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 821272253) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 739971277
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f4fc103f43c103070c1cf04ccc3fc0c0c0fc003030c0cf0cfc0fcc
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3c3cc3f300cf0fecff80f30cf8f02c0f8302cff7002cc0b33e
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
