import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c614M : Machine 4 := unpackMachine4 4975175207
noncomputable def c614tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33100cf43fc0cff000031cf30033c0000000cc00f30333c0
noncomputable def c614tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf230fc800f2303c80cf230ff4cffd03cf4cf3d303f4c032
noncomputable def c614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c614tll c614tlr
noncomputable def c614trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf3ccfcccffecc0cf30f3303f8ccfe300f8c33e33cf8c3fe
noncomputable def c614trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3f30cfcf33f33cfccc3c3f0f0c03f300f0cc3f3f0f
noncomputable def c614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c614trl c614trr
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c614t⟩
theorem c614tll_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tll.values = true := by
  decide +kernel
theorem c614tlr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tlr.values = true := by
  decide +kernel
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c614tll c614tlr (by decide +kernel) c614tll_closed c614tlr_closed
theorem c614trl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614trl.values = true := by
  decide +kernel
theorem c614trr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614trr.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c614trl c614trr (by decide +kernel) c614trl_closed c614trr_closed
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 4981575207
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c8cf3d303f4c33d00cc4033d03cf733c0cf30033c00330000000c30330c00f3000031
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf33f3f0fcc33f330fcc03c330f0fc3f303330cf8cf3e30fc8c0f2033c8ccf2300f8300f
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 2) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 4984775207
noncomputable def c616tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf10cfc730f100cc430f10f3c433c0ccf003cc0000000cc0cf3000031
noncomputable def c616tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c80cf2303f4c032003c8c33d03cf73ff103fc43ff100cf4cf3d
noncomputable def c616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c616tll c616tlr
noncomputable def c616trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff8cffe333f803fe30ff8c33e33cf8cff230fc80ff2300f8c0fe
noncomputable def c616trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3f3fcfcf33c33cfccf3c3f0fcfc3c330f0c03f300fccc3f30cf
noncomputable def c616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c616trl c616trr
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c616t⟩
theorem c616tll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tll.values = true := by
  decide +kernel
theorem c616tlr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlr.values = true := by
  decide +kernel
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c616tll c616tlr (by decide +kernel) c616tll_closed c616tlr_closed
theorem c616trl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trl.values = true := by
  decide +kernel
theorem c616trr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trr.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c616trl c616trr (by decide +kernel) c616trl_closed c616trr_closed
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 4991175207
noncomputable def c617tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3100cf400310ff033fc000cc433c0ccf003cc0000000cc0cf3000fc0
noncomputable def c617tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf230fc8c0f2300c800f2033c8c3fd03ff4c0fd03cf4cf3d00ff4cffd
noncomputable def c617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c617tll c617tlr
noncomputable def c617trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf30cfcf30f3cc0cc30f30f3ccccfe30ff8cf3e300f8c33e303f8cffe
noncomputable def c617trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf3f3fcfcfc3f30cfcf33c330fccc3c300f0ffcf3ff3cc03c3f0f
noncomputable def c617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c617trl c617trr
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c617t⟩
theorem c617tll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tll.values = true := by
  decide +kernel
theorem c617tlr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlr.values = true := by
  decide +kernel
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c617tll c617tlr (by decide +kernel) c617tll_closed c617tlr_closed
theorem c617trl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trl.values = true := by
  decide +kernel
theorem c617trr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trr.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c617trl c617trr (by decide +kernel) c617trl_closed c617trr_closed
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 4949583207
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8c0fd333f4cffd030c433f1000000f00000c43ff1
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f33f3cffcc300fcc0cf3c3333cc800f203f3b3f33
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 2) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 4981583207
noncomputable def c619tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf31033c73fc003f003fc0000c73cc00cf0330c00000030c00f30333c0
noncomputable def c619tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c80cf2303f4c032003c8c33d03cf733f1cf3c433f100cf4cf3d
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c619tll c619tlr
noncomputable def c619trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff8cffe333f803fe30ff8c33e33cf8cff200fc8c3f2300f8c0fe
noncomputable def c619trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf3f3fcfcc33c3ccfcf33c3f0fcfc3c330f0c03f300fccc3c30cf
noncomputable def c619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c619trl c619trr
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c619t⟩
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tll.values = true := by
  decide +kernel
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlr.values = true := by
  decide +kernel
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619trl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trl.values = true := by
  decide +kernel
theorem c619trr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trr.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c619trl c619trr (by decide +kernel) c619trl_closed c619trr_closed
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 4933591207
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80f2c3c8cf203f70fd0000031c0c7032
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333f00ecfc8ff2ffc8c33
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 4949591207
noncomputable def c621tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f40031030c4030000000f0003f000f300
noncomputable def c621tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc8c332003c8c032303f4ccfd30ff4cc32
noncomputable def c621tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c621tll c621tlr
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf3cf0cf3f33c300fcc3cf3cf30f03f3c33f333b30330033bc00ef303bc30ef033b3333
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c621t⟩
theorem c621tll_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tll.values = true := by
  decide +kernel
theorem c621tlr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tlr.values = true := by
  decide +kernel
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c621tll c621tlr (by decide +kernel) c621tll_closed c621tlr_closed
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 4965591207
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c80fdc3f7032c0c403d0000c0000c703d
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33303fc0f3fcbff2f3c83f2cfcb03e
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 4981591207
noncomputable def c623tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3f60bcea75d583f60b0674fd58ef60b0674fd585d97d00019d40000000000010000000cea75100000fd00019d4001d8b0674fd58
noncomputable def c623tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xef7b0ce9fa9ad01fb0ce9fa9ad3f7b0ce9fa9ad000ec000099ad000000000228100000d4ea22815d9760000999d000ecce9fa9ad
noncomputable def c623tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4211180246097240) c623tlll c623tllr
noncomputable def c623tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xfdd3f53ec20000700133eb200007d3f53eb2b2fb000000ca60000006753a9e01fb000000ca6ec17606753aae000ec0000058a0000000045382000009d44538282ecb0033a9f53f7b0d4eba9adef7b0d4eba9ad000070033a9f55d97600000382000eccea7558a
noncomputable def c623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34844346919341) c623tll c623tlr
noncomputable def c623trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xb2ec700000483ef7b0cea755eaec176000195eaef7b00674f5ea01fb00674f5ea3f7b00674f5ea3f7b0cea755eaec1760033a7ceef7bd9d753ec23b1760033a7ce01fbd9d753ec23f7bdd3f53ec2ef7bdd3f53ec2000fd9d753ec23f7bd9d753ec282ecb00133eda
noncomputable def c623trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x82ecb00000b6701d8b06753b57ef60b06753b573f7bdd4eba84fef7bdce9fa84f01fbdd4eba84fef7bdd4eba84f01fbdce9fa84f5d97d0000984f000fdce9fa84fef60b0033ab3f000070000261700007d4ea26173f60b0033ab3f000fd0000984f3f7bdce9fa84f
noncomputable def c623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32482837660803) c623trl c623trr
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34900165344962) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 5 0x33ad4ebace9fa00019cea75067530674f00009d4ea20000200000), (unpackWindows 17 4 5 0xef7bd3f7bd01fbd5d97d000fd5d976ec176ef7b03f7b001fb0000ec82ecbef60b3f60b01d8b0000700000), c623t⟩
theorem c623tlll_closed : every (GhostNGram.checkLocal c623M c623S 3) c623tlll.values = true := by
  decide +kernel
theorem c623tllr_closed : every (GhostNGram.checkLocal c623M c623S 3) c623tllr.values = true := by
  decide +kernel
theorem c623tll_closed : every (GhostNGram.checkLocal c623M c623S 3) c623tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4211180246097240) c623tlll c623tllr (by decide +kernel) c623tlll_closed c623tllr_closed
theorem c623tlr_closed : every (GhostNGram.checkLocal c623M c623S 3) c623tlr.values = true := by
  decide +kernel
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 3) c623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34844346919341) c623tll c623tlr (by decide +kernel) c623tll_closed c623tlr_closed
theorem c623trl_closed : every (GhostNGram.checkLocal c623M c623S 3) c623trl.values = true := by
  decide +kernel
theorem c623trr_closed : every (GhostNGram.checkLocal c623M c623S 3) c623trr.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 3) c623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32482837660803) c623trl c623trr (by decide +kernel) c623trl_closed c623trr_closed
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 3) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34900165344962) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 4949599207
noncomputable def c624tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfd03fc40c3d303f400310000033000fc0003f1
noncomputable def c624tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ce33cc800f203fc8cc3203ff4cffd300c8c332
noncomputable def c624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c624tll c624tlr
noncomputable def c624trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf3cfccc00f3cc3cf3c3330f38cfcecc0cf3333
noncomputable def c624trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c3c0f0cf3f3ff3ccfcc0ff30ffcc300f
noncomputable def c624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c624trl c624trr
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c624t⟩
theorem c624tll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tll.values = true := by
  decide +kernel
theorem c624tlr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlr.values = true := by
  decide +kernel
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c624tll c624tlr (by decide +kernel) c624tll_closed c624tlr_closed
theorem c624trl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trl.values = true := by
  decide +kernel
theorem c624trr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trr.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c624trl c624trr (by decide +kernel) c624trl_closed c624trr_closed
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 4981599207
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032003c80f3d303f40ffd000c403f10000033c00ff000ff1
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c33f303fcc300f33ffb3033303f8ccfe30ff80cf3
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 4997447327
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cc300f003c800ce3033800310c0c4000c00000c000c0030c032
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 4997447527
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc4c032000c403310ccc7003c00cf00cc000000c0c033303033c
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f30330c03f300f303380cce303c80cf2333c8ccce
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 5000695207
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cc300f003c800ce30338000dc0034003100000c0000c0c4c032
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 2) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 5000775207
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cf4c032cccc7003d00cf4003100cc40cc000000c0c0333003331
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f30330c03f300f303380cce303c80cf2333c8ccce
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 2) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 5013455207
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf32003c8cc3203034c03230cc83f00000c4330000000030003c000c31
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0f03f33f3cc3cf3cf3cffcf3c33ccccccfce33338c3cecc0cf3f33
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 5013463207
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032c0cc40c0d330340031000003300ccc000331
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0c03f300f0cc3cc0ce303c80cf2333cb3033
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 2) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 5013471207
noncomputable def c632tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c80c31030343f0000000330003c000031
noncomputable def c632tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf38c0ce33338cf3200cc8c33203cc800f2
noncomputable def c632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c632tll c632tlr
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03f3ff30c03f33f3cf3cc33f30ffcf30f3cfccc30f3cf0cc0fce33f3b3033ccccc3cf3
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c632t⟩
theorem c632tll_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tll.values = true := by
  decide +kernel
theorem c632tlr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tlr.values = true := by
  decide +kernel
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c632tll c632tlr (by decide +kernel) c632tll_closed c632tlr_closed
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 2) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 5013479207
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f233034c032003c80031000003300ccc000c0d
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0c03f300f0cc3c0333333c8c0cecc0cf0333
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 5013495207
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30338ccce30cc8cf32003c80c0d300c83f00000003300000c4cc32
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03f3cf3ccfcf3ff3ccccf3f3333f3b3033cf0cf30f3
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 5013503207
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30338ccce30cc8cf32003c80c0d300c83f00000003300000c4cc32
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03f3cf3ccfcf3ff3ccccf3f3333f3b3033cf0cf30f3
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 5013511207
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ce003c800ce30cc8c032330c8cf32030340031030c433000000003000fc000032
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c3c0fccfcf30f3cf3cf3ff3ccccc3c33cf0cc303330f38cfcecc0cf3f33
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 5013519207
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30338ccce30cc8cf32003c80c0d300c83f00000003300000c4cc32
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0fcf3cf33f3cffcf3333cfccf303333f380033cf0cf30f3
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 5013535207
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c0cecc0cc0c3d000003300000c4c032
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 5013543207
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc800f2330c80c3d300c8c3320ccc40031030c433000000003000fc003f31
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c3c0fccfcf30f3cf3cf3ff3ccccf3033cf0ccc3ce03338ccce33f3b3f33
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 5013559207
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303380cce33cc8cc3230cc800f2030f40031030c433000000003000fc00c032
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c3c0fccfcf30f3cf3cf3ff30fccc3333ccccf303330f38cfcecf0cf3f33
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 5013575207
noncomputable def c641tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cc0033003cc00c3033f000030330c0ccc033c000cc0330000000030000f0003f00
noncomputable def c641tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c80cf233cc8cc3230cc800f230cf4cc3d00cf4c03d00cc4003d030f4c032
noncomputable def c641tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c641tll c641tlr
noncomputable def c641trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f3ccccf3f33cc0ccc3ce33f3b3c3330338c30e33c38c00e30fc8cff233038ccce
noncomputable def c641trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf3f3fcfcc33c3f0fcfc3f3ccf0cc3c3c0fcf03c300fccfcf3ff3cc03f330f
noncomputable def c641tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c641trl c641trr
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c641t⟩
theorem c641tll_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tll.values = true := by
  decide +kernel
theorem c641tlr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tlr.values = true := by
  decide +kernel
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c641tll c641tlr (by decide +kernel) c641tll_closed c641tlr_closed
theorem c641trl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641trl.values = true := by
  decide +kernel
theorem c641trr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641trr.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c641trl c641trr (by decide +kernel) c641trl_closed c641trr_closed
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 5013583207
noncomputable def c642tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf40031003c433000000030000f0003f00
noncomputable def c642tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303803f230038cf32300c8cc3230cc800f2
noncomputable def c642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c642tll c642tlr
noncomputable def c642trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccf3033cf0ccc3ce33c38c0ce33338cfce
noncomputable def c642trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3c0f0c33f3ff3cc3cf3cf3ccfcc300f
noncomputable def c642tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c642trl c642trr
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c642t⟩
theorem c642tll_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tll.values = true := by
  decide +kernel
theorem c642tlr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tlr.values = true := by
  decide +kernel
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c642tll c642tlr (by decide +kernel) c642tll_closed c642tlr_closed
theorem c642trl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trl.values = true := by
  decide +kernel
theorem c642trr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trr.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c642trl c642trr (by decide +kernel) c642trl_closed c642trr_closed
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 5013591207
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30338ccce30cc8cf32003c80c3d300c83f00000003300000c4cc32
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03f3cf3ccfcf3ff3ccccf3f3333f3b3033cf0cf30f3
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 5013599207
noncomputable def c644tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f40031000f433000000030000f0003f00
noncomputable def c644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c38c00e3303800f2330c8c33233cc803f2
noncomputable def c644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c644tll c644tlr
noncomputable def c644trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccf3c33ccccccfce30338ccce30f3b3033
noncomputable def c644trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3c0f0c33f3ff3cc3cf3cf3ccfcc300f
noncomputable def c644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c644trl c644trr
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c644t⟩
theorem c644tll_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tll.values = true := by
  decide +kernel
theorem c644tlr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tlr.values = true := by
  decide +kernel
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c644tll c644tlr (by decide +kernel) c644tll_closed c644tlr_closed
theorem c644trl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trl.values = true := by
  decide +kernel
theorem c644trr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trr.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c644trl c644trr (by decide +kernel) c644trl_closed c644trr_closed
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 2) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 5016647207
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf2300c800f2303c8333100000003100cc73331
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f300f0cc3f3033303380cce33338300f
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 5045455207
noncomputable def c646tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9aea47407726ba935eba400655a3ae901355683ba400655a00000002281002404d55a0ee68019d58eb9a0067560ee68135d58000000004000038135d38eb9a04d7560ee90135568
noncomputable def c646tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x114e080005551382ef5c0caa324077032a8c93f5c0caa325cdb00003823f5c9aaa32400026aa8c901dc9aaa324fd7033a935ef5c9aea4d4077033a935ef5c0cea4d7bd726aa8c9
noncomputable def c646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088546384181) c646tll c646tlr
noncomputable def c646trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf9547ae807ee551eba3f7b5547ae8003d551eba01fb5547aebbded551ebaef5c0065aabbd701356aa3f5c0065aa807701356aa736c0026a79cdb0000ca63f5c04d5aa80770009ab6
noncomputable def c646trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xeb9a0026d5fae68000b67ef7a0ca9d1c07e832a7473f7a0ca9d1cee68009b573f7a9aa9d1c003a6aa74701fa9aa9d1cee68000483ef7b9547ae9b638000483000e0009c5fbdea6aa747
noncomputable def c646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1090625281722) c646trl c646trr
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31943820938) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x6409a832a4d5400240010000), (unpackWindows 11 3 5 0x1def4fde80fd736ddeb8fd700eeeb9a77340038000), c646t⟩
theorem c646tll_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tll.values = true := by
  decide +kernel
theorem c646tlr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tlr.values = true := by
  decide +kernel
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088546384181) c646tll c646tlr (by decide +kernel) c646tll_closed c646tlr_closed
theorem c646trl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646trl.values = true := by
  decide +kernel
theorem c646trr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646trr.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1090625281722) c646trl c646trr (by decide +kernel) c646trl_closed c646trr_closed
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31943820938) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 5045463207
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c33cf03fc8c0fecc0cc0f0d300c800310000033c000fc400f2
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 5045471207
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c30cf303f803f2300fb3033300c8030d03c3433c00000030c0000c400f2
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 2) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 5045479207
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c33cf303fb303300fccc032003c800310000033c003c340ff2
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 5045495207
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c8c032330c8cf320ff000031000000c000cf000f0d
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccfcf3ff30c03f3c33333f8cffecc0cf3f33
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 5045503207
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c8c032330c8cf32000c40c310000033c00ff000f0d
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccfcf3ff30c03f3c33333f8cffecc0cf3f33
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 2) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 5045519207
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f8cc3233cc800f2000c40f0d0000033c00ff00c032
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccfcf3ff30c03f3c3333ffb3033030cf3f33
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 2) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 5045535207
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c0fecc0cc0f3d0000033c0000c4c032
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 2) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 5045543207
noncomputable def c654tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3103f003fc0cff0033c00000030c0cc30333c0
noncomputable def c654tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf73ff100cf733f10c3c730f10cfc43ff1
noncomputable def c654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c654tll c654tlr
noncomputable def c654trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fe33fc8c03e303f80cf233cf4c032003c8c3f2
noncomputable def c654trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f30cfccf3c300f03ff8cffecc0cc3f0f
noncomputable def c654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c654trl c654trr
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c654t⟩
theorem c654tll_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tll.values = true := by
  decide +kernel
theorem c654tlr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tlr.values = true := by
  decide +kernel
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c654tll c654tlr (by decide +kernel) c654tll_closed c654tlr_closed
theorem c654trl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654trl.values = true := by
  decide +kernel
theorem c654trr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654trr.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c654trl c654trr (by decide +kernel) c654trl_closed c654trr_closed
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 2) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 5045551207
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0323fcf7ff3d03cf4f33dfccf43f3d000c4f3c0fcf03f0c000000f0c00cf00333d
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cf0c03fc0fecc0cff00ff00f8f3f2fcfcbf0f2003c8f0f20cfc8c0fe
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 2) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 5045559207
noncomputable def c656tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3103f003fc0cff0033c00000030c0cc30333c0
noncomputable def c656tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc800f2033c8cf3d00cf4c33d03cf4c032
noncomputable def c656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c656tll c656tlr
noncomputable def c656trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f333ffb30330c3ccc3fe300f8c0fe00ff80ffe
noncomputable def c656trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f30cfccf3c300fccfcc3ff3cffcc3f0f
noncomputable def c656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c656trl c656trr
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c656t⟩
theorem c656tll_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tll.values = true := by
  decide +kernel
theorem c656tlr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tlr.values = true := by
  decide +kernel
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c656tll c656tlr (by decide +kernel) c656tll_closed c656tlr_closed
theorem c656trl_closed : every (GhostNGram.checkLocal c656M c656S 2) c656trl.values = true := by
  decide +kernel
theorem c656trr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656trr.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c656trl c656trr (by decide +kernel) c656trl_closed c656trr_closed
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 2) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 5045575207
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c8cf3d300c8c33d00cc4033d03cf733c0cf30033c00330000000c30330c00f3000031
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf33f3f0fcc33f330fcc03c330f0fc3f303333cf8c0fe300f80cf2333c8c3f230cf8300f
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 2) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 5045583207
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032033c4033d03cf433c00000030c00f3000031
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccfcc0cc300f0c33ccf3e00fc8c03e30cf8c0fe
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 2) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 5045591207
noncomputable def c659tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfb726788addedc99e22b40000002281000099e227407726788addb9604cf140ee58017c50000000004000038133c303b9604cf1436e58017c50
noncomputable def c659tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3cf11dba01f73c476e9cba000999e72e80002e9807600099ae00000114e080004f113823edc0be22b77b702f88ad72e80000e08076000058a
noncomputable def c659tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31946934445) c659tll c659tlr
noncomputable def c659trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x37b700175e25d0e000120cfb701335e2dedc04cd788fb700175e23ef77c476eb7bddf11dbadef73c476e8003df11dba01f77c476e807701335e2
noncomputable def c659trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x36e58009a4fdb96000297cfbd82f8747def60be1d1cee58009a4f3ef699e1d1f7bda678747000e000985c003a67874701f699e1d1c07d82f8747
noncomputable def c659tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015088678019) c659trl c659trr
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1081743580602) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xbe133c0017026600240010000), (unpackWindows 12 3 5 0xdef67dec07db974dedc7db807700ecdb96772c0038000), c659t⟩
theorem c659tll_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tll.values = true := by
  decide +kernel
theorem c659tlr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tlr.values = true := by
  decide +kernel
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31946934445) c659tll c659tlr (by decide +kernel) c659tll_closed c659tlr_closed
theorem c659trl_closed : every (GhostNGram.checkLocal c659M c659S 2) c659trl.values = true := by
  decide +kernel
theorem c659trr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659trr.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015088678019) c659trl c659trr (by decide +kernel) c659trl_closed c659trr_closed
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 2) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1081743580602) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 5045599207
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf200cf40f3d300c833c00000030c00f3000031
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf033cc300f0c33cc0fe300f8c33e33cfb3033
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 2) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 5048647207
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c300f0cf3ccffe30ff80ffecc0cc0ff2300c800f203fc40000000c433f10ffc4c0fe
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 2) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 5061447207
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf303c00e30cfc0f33c80f2c3cb0310000031c0cbcf2
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 5077447207
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc332003c8c032030c43c31330c8c300000c4cc0000000c00000c003031
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccf30f3c3c0fcc3cc300f3033f3033cf0cc00cec303b030ec033b3333
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 2) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 5080647207
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf303c00e30cfc0f33c80f2c3cb0310000031c0cbcf2
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 5093455207
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb00dc0cb0310000c0000c400d
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fc0f033cc3333cbcf200f8c0f
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 5093503207
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f2303cbc032c0034c032003c8c031f00c40031000003000c00c4000d
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cfcc03cf00ffc03f003ecc0ccf0f20c3cb30f2fc3c8300f
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 2) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 5093591207
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb03dc0cb0310000c0000c403d
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fc0f033cc3333cbcf200f8c0f
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
