import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c1228M : Machine 4 := unpackMachine4 10269119437
noncomputable def c1228tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x13348d7b9ac4cd2c7666b0d148d7b9ac4cd2b7666b133480039ac3452b7666b0d14b1d99ac000c000e252299800048c9a660001231334800018000000000600d14800018001a20001230d1480039ac
noncomputable def c1228tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb006bdb84cd2e63b2c1334806bdb84cd3b5bb2c1334e56ecb03453b5bb2c0d14b98ecb04cd235bb2c1334b99b9ac345235bb2c1334ed7b9ac4cd395ee6b0d14ed7b9ac3452e66e6b0d14e56ecb0
noncomputable def c1228tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 898962536876) c1228tlll c1228tllr
noncomputable def c1228tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2699e56e4e49a6635b9392299e56e4e4000ce66e350003657b8d4000db5ee3522998d6e4e4002cc7336e000b2dccdb84cd2c7336e1334b36bdb8002cecaf6e1334af6bdb84cd2b7336e00030d7b8d4
noncomputable def c1228tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a2cdad3b2299b36b4ec8a66bdad3b2699bb2b4ec01a2bdad3b2699af6b4ec01a2ecad3b2299806b4ec9a6601ad3b2699b98e4e49a67b5b9392299b98e4e401a201ad3b2299bb2b4ec
noncomputable def c1228tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377781798116) c1228tlrl c1228tlrr
noncomputable def c1228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319824965048) c1228tll c1228tlr
noncomputable def c1228trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2299b1d95a59a66b765694068b1d95a501a2b76569629980035a59a66000d696299add95a50000000ca06299b1cc4ec9a66c7313b2699adcc4ec01a2b7313b2299adcc4ec01a2c7313b006880035a5
noncomputable def c1228trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbdd4c0800033753020000e66eb640000d7bad9000195eeb6400000653028a66e66d696299ed7b5a59a67b5ed696299e57b5a58a6635ed6966998d7b5a59a6795ed696699b99b5a5
noncomputable def c1228trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652597228965) c1228trll c1228trlr
noncomputable def c1228trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3006b7478a66e63989a699b98e6269a67b5b9898068ed6e6268a67b5b9898068b98e6268a6795b989a6998d6e62601a395b98980688d6e626000195bac68000398eb1a8a6635b989a699e56e626
noncomputable def c1228trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3452c731d3d334b1cc74f3452b731d3cd14b36b74f4cd2cdadd3d334adcc74f3452bdadd3cd14bb2b74f4cd2ecadd3cd14806b74f000cb731d1c00331cc7474cd201add3d334af6b74f
noncomputable def c1228trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 867350343) c1228trrl c1228trrr
noncomputable def c1228tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14084890) c1228trl c1228trr
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652598875372) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x1ccded7bcaf635ed8ecadd9731db5bb2b70d6e6398b7319b5af6b765601ac0018000), (unpackWindows 7 3 5 0x134ce29980d14cd268a40030000), c1228t⟩
theorem c1228tlll_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tlll.values = true := by
  decide +kernel
theorem c1228tllr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tllr.values = true := by
  decide +kernel
theorem c1228tll_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 898962536876) c1228tlll c1228tllr (by decide +kernel) c1228tlll_closed c1228tllr_closed
theorem c1228tlrl_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tlrl.values = true := by
  decide +kernel
theorem c1228tlrr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tlrr.values = true := by
  decide +kernel
theorem c1228tlr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377781798116) c1228tlrl c1228tlrr (by decide +kernel) c1228tlrl_closed c1228tlrr_closed
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319824965048) c1228tll c1228tlr (by decide +kernel) c1228tll_closed c1228tlr_closed
theorem c1228trll_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228trll.values = true := by
  decide +kernel
theorem c1228trlr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228trlr.values = true := by
  decide +kernel
theorem c1228trl_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652597228965) c1228trll c1228trlr (by decide +kernel) c1228trll_closed c1228trlr_closed
theorem c1228trrl_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228trrl.values = true := by
  decide +kernel
theorem c1228trrr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228trrr.values = true := by
  decide +kernel
theorem c1228trr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 867350343) c1228trrl c1228trrr (by decide +kernel) c1228trrl_closed c1228trrr_closed
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14084890) c1228trl c1228trr (by decide +kernel) c1228trl_closed c1228trr_closed
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652598875372) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 10275519437
noncomputable def c1229tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x345b9de76e1336af79db8002cbde76e000b006bdb8345a01af6e1336806bdb8345abde76e0d1480039ac9a660001230003000389401a2000123000000001803452000060133480001808a66000123133480039ac
noncomputable def c1229tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2299e7794ec9a66bde53b0068e7794ec01a2bde53b2299806b4ec9a6601ad3b2299af794ec4cd3bcee7913348d7b9e43453bcee7900036f3b8d4002d9de76e00030d7b8d4345235ee790068806b4ec
noncomputable def c1229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1320408292792) c1229tll c1229tlr
noncomputable def c1229trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x35bac680002f7530200019dd4c080006f3bad99a67bcef2d40000d7bad900000194c08068ef3bcb58a6635ef2d66998d7bcb59a66000d694000000328101a2000d69629980035a501a235ef2d6299ef3bcb5
noncomputable def c1229trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1334e77974f4cd2bde5d3cd14e77974f4cd201add3c0036779747345201add3cd14af7974f000c01add1e299ef2e6a69a67bcb9a9a6998d6e6a601a235b9a9a2998d6e6a601a3bcb9a980032f79747
noncomputable def c1229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116583194) c1229trl c1229trr
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652653458668) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bcec6bde7795ef201ac0018000), (unpackWindows 7 3 5 0x134ce29980d14cd268a40030000), c1229t⟩
theorem c1229tll_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tll.values = true := by
  decide +kernel
theorem c1229tlr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tlr.values = true := by
  decide +kernel
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1320408292792) c1229tll c1229tlr (by decide +kernel) c1229tll_closed c1229tlr_closed
theorem c1229trl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229trl.values = true := by
  decide +kernel
theorem c1229trr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229trr.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116583194) c1229trl c1229trr (by decide +kernel) c1229trl_closed c1229trr_closed
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652653458668) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 10278719437
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4cf1f3c7ffc0ff0ffc03c4cfcf0f00fc0fc0030f0c00f030f3cfc
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cffefcf83fefff833e0c083c23ff7ff133f7cfdfff4f3e
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 10281919437
noncomputable def c1231tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cff00c0f3c3f003fc0cff0fc0c003f0000c3c0303c0c0c3f0
noncomputable def c1231tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff330fc3c3f3f0fc303f3c0fc3c0f3f03c003f030fc
noncomputable def c1231tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c1231tlll c1231tllr
noncomputable def c1231tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ffc3fff0cffcf3ff03ffc3cff3f3fcf0ff033fcccff00ffc
noncomputable def c1231tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f4fff1fffc430fd03fc43ff1003c4f0f1fc3c73ff1
noncomputable def c1231tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c1231tlrl c1231tlrr
noncomputable def c1231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c1231tll c1231tlr
noncomputable def c1231trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c23cf0bff0200f0833c20fc0b3f02fc3f7f00203c08ff02
noncomputable def c1231trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf80f3e33cfbcf3e3ff0bffc203f083fc2cff0bf03e
noncomputable def c1231trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259010) c1231trll c1231trlr
noncomputable def c1231trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffef3ff8f3fefcff80ffefc3f833fe3fcfbff3e3c3fb33fe
noncomputable def c1231trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cf00f3cc3cfcfff8fffeffffbc3cf
noncomputable def c1231trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c1231trrl c1231trrr
noncomputable def c1231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212798) c1231trl c1231trr
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1231t⟩
theorem c1231tlll_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tlll.values = true := by
  decide +kernel
theorem c1231tllr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tllr.values = true := by
  decide +kernel
theorem c1231tll_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c1231tlll c1231tllr (by decide +kernel) c1231tlll_closed c1231tllr_closed
theorem c1231tlrl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tlrl.values = true := by
  decide +kernel
theorem c1231tlrr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tlrr.values = true := by
  decide +kernel
theorem c1231tlr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c1231tlrl c1231tlrr (by decide +kernel) c1231tlrl_closed c1231tlrr_closed
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c1231tll c1231tlr (by decide +kernel) c1231tll_closed c1231tlr_closed
theorem c1231trll_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231trll.values = true := by
  decide +kernel
theorem c1231trlr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231trlr.values = true := by
  decide +kernel
theorem c1231trl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259010) c1231trll c1231trlr (by decide +kernel) c1231trll_closed c1231trlr_closed
theorem c1231trrl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231trrl.values = true := by
  decide +kernel
theorem c1231trrr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231trrr.values = true := by
  decide +kernel
theorem c1231trr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c1231trrl c1231trrr (by decide +kernel) c1231trrl_closed c1231trrr_closed
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212798) c1231trl c1231trr (by decide +kernel) c1231trl_closed c1231trr_closed
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 10291519437
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc33f3cfcfcf3c3c3cf00fcffc3cf00fc3f3000c3c3003c0c3c
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf3cf83c20cfbf3efff7cfd3ff43f1fff00f133f4302
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
