import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c611M : Machine 4 := unpackMachine4 1141119267
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1300f43fcc000c403f10ff00300c0000330000cf0033cc
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf303fccc3fe33ff830f303fc8c0fe00ff4c032003c8ccfe
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 1144319267
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f433f103fc43ff10cf303fcc0000330000c0300031
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff303ff8cffe0c3ccc0fe300c800f203fc8c3fe
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 1150719267
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40ff1300f403fd0cf303fcc0000330000c0300031
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30c3cc33f303fccc3fe003c80ff2303f8cffe
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 2) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 1157119267
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2c0c80f200f4031c0c703d33300ccc330c0c0000c00f033ccc
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3ff3b3ce3f380f3c03bff2003b3f2f3c83f23fc83ce
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 1160319267
noncomputable def c615tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f330fccff33c0c0000c003030ccc
noncomputable def c615tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2cff703203cb0fd00f703d03f43fd
noncomputable def c615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c615tll c615tlr
noncomputable def c615trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cec03b0ce0f38ff2f3c83f2cfcbff2
noncomputable def c615trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3ff380f3c3cfcf3
noncomputable def c615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c615trl c615trr
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c615t⟩
theorem c615tll_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tll.values = true := by
  decide +kernel
theorem c615tlr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tlr.values = true := by
  decide +kernel
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c615tll c615tlr (by decide +kernel) c615tll_closed c615tlr_closed
theorem c615trl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615trl.values = true := by
  decide +kernel
theorem c615trr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615trr.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c615trl c615trr (by decide +kernel) c615trl_closed c615trr_closed
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 1163519267
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cb0f233cb032c0f403203cb031f330031f0300003000c0c333003d
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3ff3b3ce3f380f3c33b00e033bff2cfc8ff200383ce
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 1173119267
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4300c0f030003103c033f00000033000cf00333c0
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf3003c803ce0c3cccc32330f4cf3d300c8cf32
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 1176319267
noncomputable def c618tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33330c0f030300ccc0333c0ccf3033f00cc3033c00000033000ccc0333c0
noncomputable def c618tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf310fcc43331cf0c40331cccc43031cc0c73ccccfc3330cc000c43c31
noncomputable def c618tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c618tll c618tlr
noncomputable def c618trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf230fc8c0f233cc800f2033c8c032330c8c33d300f4cc3d33cf4c332
noncomputable def c618trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf3cf3cc30f300f38c3cecc3ccc0ce03338cf0e33038c30e00338ccce
noncomputable def c618tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c618trl c618trr
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c618t⟩
theorem c618tll_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tll.values = true := by
  decide +kernel
theorem c618tlr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tlr.values = true := by
  decide +kernel
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c618tll c618tlr (by decide +kernel) c618tll_closed c618tlr_closed
theorem c618trl_closed : every (GhostNGram.checkLocal c618M c618S 2) c618trl.values = true := by
  decide +kernel
theorem c618trr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618trr.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c618trl c618trr (by decide +kernel) c618trl_closed c618trr_closed
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 2) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 1182719267
noncomputable def c619tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33330c0f030300ccc0333c0ccf3033f00cc3033c00000033000ccc0333c0
noncomputable def c619tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf32003c8cc3233cf4c03230cc8c03d330f73ccccfc3330cc000c4c33d
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c619tll c619tlr
noncomputable def c619trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ce30f380cce00338c0ce33338cc0e30c38c3f2033c8ccf230038cf0e
noncomputable def c619trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf3cf3cc30f30fccf3f33cc3cc3333ccccf3c33cc0cc3c3300ccc0f33
noncomputable def c619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c619trl c619trr
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c619t⟩
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tll.values = true := by
  decide +kernel
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlr.values = true := by
  decide +kernel
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619trl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trl.values = true := by
  decide +kernel
theorem c619trr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trr.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c619trl c619trr (by decide +kernel) c619trl_closed c619trr_closed
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 1189119267
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf2c0c803dc0f40f200c4cccf330c0c0000c00f033031
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f33ffbffec3cf03e0ff8ff20fcb3f2ffcb3fe
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 1205119267
noncomputable def c621tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff00300cccf000fc00ff003cc0cf30030c0000033000cc30033c0
noncomputable def c621tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc40f31cf33333cccff3030cccc3303f0c0cc33330ccfc303ccc
noncomputable def c621tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c621tll c621tlr
noncomputable def c621trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc8cff2033c8ccf200fc8c032003c80f3d00cf4c33d33cf4c0f2
noncomputable def c621trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3cf3cf30c3cf30f3033cc03fe30ff8c0fe30cf8cf3e333f8cffe
noncomputable def c621tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c621trl c621trr
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c621t⟩
theorem c621tll_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tll.values = true := by
  decide +kernel
theorem c621tlr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tlr.values = true := by
  decide +kernel
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c621tll c621tlr (by decide +kernel) c621tll_closed c621tlr_closed
theorem c621trl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621trl.values = true := by
  decide +kernel
theorem c621trr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621trr.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c621trl c621trr (by decide +kernel) c621trl_closed c621trr_closed
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 1208319267
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff1000c433f103fc433cc0000330000c0303fcc
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f330ff80ffe33ff8c0fe300c800f203fc803fe
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 1211519267
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2c0c80f200f4031c0c703d3f30cccf330c0c0000c00f033fcc
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3fffb3fe3ff80f3c3fbff2c0fb3f2f3c83f23fc83fe
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 1214719267
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2000c4c03d300c833cc0000330000c0303fcc
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30c3cc33f303fcc0ffe303f803fe30ff8cffe
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 8897919267
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4300c0f030003103c033f00000033000cf00333c0
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf003c830f30f3cccc32330f4cf3d300c8cf32
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 11457919267
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c03f303fcc30f303cc800f2033cc0f3d000c4c03d0ff000000cc00033c00c030c032
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 65767287
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00f0f233cbcf200c70310000c0cf0300f2
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 193775287
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cb003c3c803203c8cf20034031c0c4c0c0000c00f03300d
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 213015287
noncomputable def c629tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc030f00fc00cc0f00030000030003003300
noncomputable def c629tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3703130c7c313c33f0cf03030ccc30031
noncomputable def c629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c629tll c629tlr
noncomputable def c629trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf200380f2c3c8cf2cc340323037c0d0c34332
noncomputable def c629trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c303cc0c0c3f338003033b0ce333b003
noncomputable def c629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c629trl c629trr
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c629t⟩
theorem c629tll_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tll.values = true := by
  decide +kernel
theorem c629tlr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tlr.values = true := by
  decide +kernel
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c629tll c629tlr (by decide +kernel) c629tll_closed c629tlr_closed
theorem c629trl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629trl.values = true := by
  decide +kernel
theorem c629trr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629trr.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c629trl c629trr (by decide +kernel) c629trl_closed c629trr_closed
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 216215287
noncomputable def c630tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c3c3000cc030c0cf000f0000030003000cc0
noncomputable def c630tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc034f31fcc400df0c433100c703130c7331
noncomputable def c630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c630tll c630tlr
noncomputable def c630trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c833203cb0f23c37f0df03430dcc34032
noncomputable def c630trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f0030c0f303333bcce0c380cec338003
noncomputable def c630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c630trl c630trr
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c630t⟩
theorem c630tll_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tll.values = true := by
  decide +kernel
theorem c630tlr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tlr.values = true := by
  decide +kernel
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c630tll c630tlr (by decide +kernel) c630tll_closed c630tlr_closed
theorem c630trl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trl.values = true := by
  decide +kernel
theorem c630trr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trr.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c630trl c630trr (by decide +kernel) c630trl_closed c630trr_closed
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 219415287
noncomputable def c631tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0c3c3300cf30000c3030f00fc00c000003000f000cc0
noncomputable def c631tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0d00cb30df03430d3c3400dc034c3100c7031f0c4c0d
noncomputable def c631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c631tll c631tlr
noncomputable def c631trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300e303bcf2c3c8cf20038f32fcc833230cbc32ccc80f2
noncomputable def c631trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30f003f3380030c0c0cec338f0e0c3b30efc38cce
noncomputable def c631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c631trl c631trr
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c631t⟩
theorem c631tll_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tll.values = true := by
  decide +kernel
theorem c631tlr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tlr.values = true := by
  decide +kernel
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c631tll c631tlr (by decide +kernel) c631tll_closed c631tlr_closed
theorem c631trl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631trl.values = true := by
  decide +kernel
theorem c631trr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631trr.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c631trl c631trr (by decide +kernel) c631trl_closed c631trr_closed
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 222615287
noncomputable def c632tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x466005534c11980054d30e66001534c00780154d30000e000a0520c98000528000000004020c38000100832600014200780054d30
noncomputable def c632tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7322a69f073060002a1d000e2a69f0408c8a9a7c10732aa6a0f0000000228102322a6a0f01cc8a9a83c0232aa6a0f0f060002a1d
noncomputable def c632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3957813759280) c632tll c632tlr
noncomputable def c632trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x114d3f368000534fb1ecc18000a74b306000a9d2cc18002a934f0600003820232aa69f041ccaa9a7c13c18002a9340000045382
noncomputable def c632trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1a7db9cf998005466b466005519af998015466b01e0000182c00069f6e2300114d3ed9800e534fb660001a7d900d198005466b
noncomputable def c632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3845455066) c632trl c632trr
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 984197057) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x55342a680aa0054a69e00280010000), (unpackWindows 11 3 5 0x701cc8119e6608cc0078660c3c1800200038000), c632t⟩
theorem c632tll_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tll.values = true := by
  decide +kernel
theorem c632tlr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tlr.values = true := by
  decide +kernel
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3957813759280) c632tll c632tlr (by decide +kernel) c632tll_closed c632tlr_closed
theorem c632trl_closed : every (GhostNGram.checkLocal c632M c632S 2) c632trl.values = true := by
  decide +kernel
theorem c632trr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632trr.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3845455066) c632trl c632trr (by decide +kernel) c632trl_closed c632trr_closed
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 2) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 984197057) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 245015287
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b100009c740765173a2000000008a040002e22281000e0009850003ae22614000000004018838000100000145c4400076004ea20
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d945c502cec43a8b9c63b113a2e718076000040b00011114e080003a8b89e000eb9d16c4ec4000038200000114e080004e8b89e
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 949831089) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x173a09d4a2e745c40274e8b7516b8880010000), (unpackWindows 4 3 5 0x1d876200038000), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 949831089) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 254615287
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x166d718c077000050b000166d708c00c42cdad600010b3667800442cdace000166cd00cee500003823b94000a0740038a166b901dc0142ca00000000100728e0000400003800271400000008a040000045382
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xa1600a10b340010000), (unpackWindows 4 3 5 0x1dc77280038000), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 193823287
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c031000340031c00c4c031cc030f00c0000030000c033f00c
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc003f000f30f23c3cbf0f2303cbc0f2c00c800f2c03c830f2
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 213031287
noncomputable def c636tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc030c0cfc00cc00030300cc00c000003000f000f00
noncomputable def c636tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0df0c400dc034031c0c4f0c0c3330cfc30c31
noncomputable def c636tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c636tll c636tlr
noncomputable def c636trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00ec3c8cf2f3cbc320ccb032cc3403230c80f2
noncomputable def c636trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3c00c303cc0cccef3380cef03830ec338003
noncomputable def c636tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c636trl c636trr
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c636t⟩
theorem c636tll_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tll.values = true := by
  decide +kernel
theorem c636tlr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tlr.values = true := by
  decide +kernel
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c636tll c636tlr (by decide +kernel) c636tll_closed c636tlr_closed
theorem c636trl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636trl.values = true := by
  decide +kernel
theorem c636trr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636trr.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c636trl c636trr (by decide +kernel) c636trl_closed c636trr_closed
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 216231287
noncomputable def c637tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c00c4c0cf030f0c3c03f000000c00f000cc0
noncomputable def c637tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0c3400dc034c0dccc4f3130c7c310cc7f31
noncomputable def c637tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c637tll c637tlr
noncomputable def c637trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c833203cb0f2c0c8c323c37f0d00cbc32
noncomputable def c637trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cccef33b0030c380cec038c0ef03b0ce
noncomputable def c637tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c637trl c637trr
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c637t⟩
theorem c637tll_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tll.values = true := by
  decide +kernel
theorem c637tlr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tlr.values = true := by
  decide +kernel
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c637tll c637tlr (by decide +kernel) c637tll_closed c637tlr_closed
theorem c637trl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637trl.values = true := by
  decide +kernel
theorem c637trr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637trr.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c637trl c637trr (by decide +kernel) c637trl_closed c637trr_closed
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 222631287
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc034003230034000dc0034300d000c4300ccc03330000000030003c0030031
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00f3003c000cc00e0000cc0030003b00f2303cb3032300c83032003cb000e
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0x330ccc00), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 245031287
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xee4000291d0000ba88a040004aa228101da01421200774257c203bb6000a1200000002281000f2a89c500038002714000eba89c50000617510000000000401c838000100000109544000776177c20
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x77425540b01dc000102c077617540b3b917c2ef580770052da2000e2849ae8ee44212bd600017c2ea78000004538200015114e08077005096d000ebbe16e4003caf85b93b900000e080004212a9e
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 950077749) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x257c2ef884af85de12ae175842428400285f0b9544ba880010000), (unpackWindows 4 3 5 0x1dc77200038000), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 950077749) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 251431287
noncomputable def c640tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3eba2422563545a1084483c3a000a560fae8048958d51600091235458048448000000004020c38000100000e000a0535458908448
noncomputable def c640tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfaa2108b2d3c18000ac74faa0048b2d3ea82422cb4003ca56d6401de014a560077891295801de844a5600000002281
noncomputable def c640tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1077668776280) c640tll c640tlr
noncomputable def c640trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x780056eb200000114e080004ad93820001295b27807d2112b75000e894acf40780052b7501f4244add4f060000382
noncomputable def c640trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7d2252a5b000e8959fa8078000060b01f4294a96c07d0916ed23ea80149728faa09125ca3ea8844972807d2116ed2
noncomputable def c640tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 950364098) c640trl c640trr
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 950348605) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x129591290a52422424480292108121001200010000), (unpackWindows 6 3 5 0x7d1f5401e078300038000), c640t⟩
theorem c640tll_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tll.values = true := by
  decide +kernel
theorem c640tlr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tlr.values = true := by
  decide +kernel
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1077668776280) c640tll c640tlr (by decide +kernel) c640tll_closed c640tlr_closed
theorem c640trl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640trl.values = true := by
  decide +kernel
theorem c640trr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640trr.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 950364098) c640trl c640trr (by decide +kernel) c640trl_closed c640trr_closed
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 950348605) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 254631287
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30032cc034003230034000dc0034300d000c4300ccc03330000000030003c0030031
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30f30c3c030cc0030030cc0c3c00f8c0f2000f800f20c0cb3032c03c8c03e
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0x330ccc00), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 193839287
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c0c400dc037c0c0000c003030031
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300fcf203cb0f233c8003
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 213063287
noncomputable def c643tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e1a7db4c199869f6d30833200020b00780172d30666005cb4c00038002814000efb0a0520c380001000000000040208380001000001a7d84019980172d20
noncomputable def c643tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20ccae5a7c1000efb69f04f060002a9dcc18000aa74003ae5a7c1822a00016260ca80005898332fb6a0f000000022810000fb08a073040002a9d
noncomputable def c643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2253966911548) c643tll c643tlr
noncomputable def c643trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3306000b9563c192d3f36b306000bccacc10002e558f06000b95600016114e080004b4fb1ecc100000e08f06000038200000114e080005b4fb1e
noncomputable def c643trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1998017266b6661a7d99ad998000040301e0000182c07869f660bcc192d3ed98f065b4fb663c196d3f36b3065b4fcda3c192d3ed9b3065b4fb66
noncomputable def c643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3506382896346) c643trl c643trr
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2253984212929) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f6d2e5ad3ec05cada7cb4f0016fb080010000), (unpackWindows 8 3 5 0x8332ccc0078660c3c1998200038000), c643t⟩
theorem c643tll_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tll.values = true := by
  decide +kernel
theorem c643tlr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tlr.values = true := by
  decide +kernel
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2253966911548) c643tll c643tlr (by decide +kernel) c643tll_closed c643tlr_closed
theorem c643trl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643trl.values = true := by
  decide +kernel
theorem c643trr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643trr.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3506382896346) c643trl c643trr (by decide +kernel) c643trl_closed c643trr_closed
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2253984212929) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 216263287
noncomputable def c644tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30c000c4330cccc30f30ccc030f00c0000030000c033f00c
noncomputable def c644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00cbc331000f7003d00cc70331300c7c0310c0c4c331
noncomputable def c644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c644tll c644tlr
noncomputable def c644trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf2f33cbf0f2033cb0cf20c3cb30f2c03c8c0f2f03c8f0f2
noncomputable def c644trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf030cc003f000cc0c3c003800cecf3c8fcf2ff3cb00ce
noncomputable def c644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c644trl c644trr
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c644t⟩
theorem c644tll_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tll.values = true := by
  decide +kernel
theorem c644tlr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tlr.values = true := by
  decide +kernel
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c644tll c644tlr (by decide +kernel) c644tll_closed c644tlr_closed
theorem c644trl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trl.values = true := by
  decide +kernel
theorem c644trr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trr.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c644trl c644trr (by decide +kernel) c644trl_closed c644trr_closed
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 2) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 222663287
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8c3100f703df0300310000c003033031
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03033b0cec3c8cf2f3cb003
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 245063287
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ca980004893b94000a67407761b7c2800000008a0400036a2281000e0009c50003b6a271400000000401ca38000100000186d44000770131c28
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x77000050b01dd86d542cee500098ce3b951c36f58ee55f0dbd600015114e08000470da9e000edbe1ae4ee5000038200000114e080005f0da9e
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 979601081) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xdbe131c61b7c36a04c6f86c70d0012da880010000), (unpackWindows 4 3 5 0x1dc77280038000), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 979601081) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 254663287
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8c3100f703df0300310000c003033031
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc303fb0fec3c8cf2f3cb003
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 197095287
noncomputable def c648tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33330c30c30030cc0c33c30c0c030c0c0f030000c0000003000c0303300c
noncomputable def c648tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3dc00f4f3310ccc73331fccc7033130cc70031fcc30003100cc7c331
noncomputable def c648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c648tll c648tlr
noncomputable def c648trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf20003b3cf2f33c83cf23f3c80cf2c33c8c0f2003cb00f2f03c8ccf2
noncomputable def c648trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c3f030c00c3ff338c003c030c3ccecf338ccce0333b0ccef3338fcce
noncomputable def c648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c648trl c648trr
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c648t⟩
theorem c648tll_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tll.values = true := by
  decide +kernel
theorem c648tlr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tlr.values = true := by
  decide +kernel
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c648tll c648tlr (by decide +kernel) c648tll_closed c648tlr_closed
theorem c648trl_closed : every (GhostNGram.checkLocal c648M c648S 2) c648trl.values = true := by
  decide +kernel
theorem c648trr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648trr.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c648trl c648trr (by decide +kernel) c648trl_closed c648trr_closed
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 2) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 203495287
noncomputable def c649tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f30c000c7330ccc030330c3cc30c0c0f030000c0000003000c0300300c
noncomputable def c649tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30032003cb003dfccc4003d000c83331cccc4c33100cc70331f0cc4f331
noncomputable def c649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c649tll c649tlr
noncomputable def c649trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ec0c3bfcf2cf3c8fcf2c0038ccf2f33c80cf2303cbc0f2c33c83cf2
noncomputable def c649trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3030fc0c33f33bfcce3000fccce0f33b0ccef0c380cce3333b3cce
noncomputable def c649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c649trl c649trr
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c649t⟩
theorem c649tll_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tll.values = true := by
  decide +kernel
theorem c649tlr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tlr.values = true := by
  decide +kernel
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c649tll c649tlr (by decide +kernel) c649tll_closed c649tlr_closed
theorem c649trl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649trl.values = true := by
  decide +kernel
theorem c649trr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649trr.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c649trl c649trr (by decide +kernel) c649trl_closed c649trr_closed
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 213095287
noncomputable def c650tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x157761b4c2855dc044f0a007761b4c2855dc014f0a15770110c2801dc014f0a00770113c2872ae00010800038002714000eda09c5000061b410000000000401ca3800010072ae00010215770050c28
noncomputable def c650tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3b6986b9000e89e1ae5caba2786b9000e29e1ae5cab8a186b972ae8861ae5cab8a786b93b94000a67400000022810000da08a05caba27873472ae8861cd1cab8a7873472aeda61cd2ee5000299d
noncomputable def c650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970192615220) c650tll c650tlr
noncomputable def c650trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ee54f0dbd2bb950c36f48ee54f0dbd2bb94002213aee50008bc2bb94000a138ee5430dbd200014c36878000504538200013c36878ee500003823b940022776ee500089dd00000114e0aee50002bc2
noncomputable def c650trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x55dc044d58d57761b456355dc044158c07761b450b55dc014158d5770053563bb954c3697aee54f0da5e3b954c3697aee5430da5ebb954c36f48ee5430da5e3b953c36978077000050b
noncomputable def c650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023631481810) c650trl c650trr
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970239276729) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x369844f029e110c0a18c368044c029811000a14c36786c30d0010da080010000), (unpackWindows 7 3 5 0xe55d57700eebb9477280038000), c650t⟩
theorem c650tll_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tll.values = true := by
  decide +kernel
theorem c650tlr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tlr.values = true := by
  decide +kernel
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970192615220) c650tll c650tlr (by decide +kernel) c650tll_closed c650tlr_closed
theorem c650trl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650trl.values = true := by
  decide +kernel
theorem c650trr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650trr.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023631481810) c650trl c650trr (by decide +kernel) c650trl_closed c650trr_closed
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970239276729) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 216295287
noncomputable def c651tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xef7df9287c7bdf7e4a1f349a0057e288692000a970077df9287c000e000a050003f1b8814000000004020a38000100a28e00004000780057e28
noncomputable def c651tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ef85f92fe93be1c6e3fa61a48afc6d101e17e4bfa4ef85f92fe93c14000ae753450002b9d7bdfc6e21f000000022810001c6e0a040038afc6c1
noncomputable def c651tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028629694588) c651tll c651tlr
noncomputable def c651trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x77f25f7c23bdfc97df08f0d0afc9367c342bf24d8003f25f7c20000dc14e080005f8dc1e3c140000e09345000038200000114e09f0d5f8dc26
noncomputable def c651trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7be17e3758cef80afcd4b7be02bf352c0785f8dd637c34015d3c8078000050b01dedc7df08ef7b71f7c27bdedc7df0b49a000050b
noncomputable def c651tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128142006210) c651trl c651trr
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128275541993) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x2bf38dc0057bf257e340010000), (unpackWindows 13 3 5 0x3e1ad268f7c0ef800f07bde77bc077a68a3c150d240038000), c651t⟩
theorem c651tll_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tll.values = true := by
  decide +kernel
theorem c651tlr_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tlr.values = true := by
  decide +kernel
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028629694588) c651tll c651tlr (by decide +kernel) c651tll_closed c651tlr_closed
theorem c651trl_closed : every (GhostNGram.checkLocal c651M c651S 2) c651trl.values = true := by
  decide +kernel
theorem c651trr_closed : every (GhostNGram.checkLocal c651M c651S 2) c651trr.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128142006210) c651trl c651trr (by decide +kernel) c651trl_closed c651trr_closed
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 2) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128275541993) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 219495287
noncomputable def c652tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bb769aad00eedcd56b4001dc014f080003aad3538000f6b4d4e00038002714000ea989c500004d5310000000000401c8380001000000db4c400003da62714
noncomputable def c652tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x61b699d000e29e1ae40005a622813b90000a6740005a6a99d000f3c36d4000000022813bb6ab5ad00eedb6d6b403bb76b5ad000002a62281
noncomputable def c652tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025928555328) c652tll c652tlr
noncomputable def c652trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x772ad0da201dcdb4368800061b438200013c368780774d50da23b900000e08000004538201dcab5a7b407736d69ed01dd6b5a7b40004c45382
noncomputable def c652trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7736d340b01dd6b4d02c077000040b01dd354d02c0772ad340b3b90ab5a138ee436d684e3b9169aa138ee44d5684e3b9186da138ee45ad684e
noncomputable def c652tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32039046562) c652trl c652trr
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32024914413) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0xa78b5acdb5956b61b69aad6b4db69aad39aa6014e786da6ab4c4a9880010000), (unpackWindows 4 3 5 0x1dc77200038000), c652t⟩
theorem c652tll_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tll.values = true := by
  decide +kernel
theorem c652tlr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tlr.values = true := by
  decide +kernel
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025928555328) c652tll c652tlr (by decide +kernel) c652tll_closed c652tlr_closed
theorem c652trl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652trl.values = true := by
  decide +kernel
theorem c652trr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652trr.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32039046562) c652trl c652trr (by decide +kernel) c652trl_closed c652trr_closed
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 2) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32024914413) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 222695287
noncomputable def c653tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x732aaea0f008c8aba83c07322aea0f008caaba83c000e000a0521cc8000528000000004020c38000100873200014200780055d30
noncomputable def c653tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x453820732aae9f0730e000aae53c180000e080038aba7c1e66005575c000000022813c18000aa7408caaba7c1
noncomputable def c653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1209034694000) c653tll c653tlr
noncomputable def c653trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e0000182c004574fb6600395d3ed9800069f6403cc18002a558004574fcdacc38000b32b30e000accacc18000a55800e574fcda
noncomputable def c653trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x69f6e73e66001559ad198015566be66005559af9980152e334660014b8cf9980052e334660054b8cd198005566b
noncomputable def c653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 111111715) c653trl c653trr
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91552542) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x55742ae80aa8055ae9e00280010000), (unpackWindows 11 3 5 0x1987000e03990233ccc119800f03c1800200038000), c653t⟩
theorem c653tll_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tll.values = true := by
  decide +kernel
theorem c653tlr_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tlr.values = true := by
  decide +kernel
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1209034694000) c653tll c653tlr (by decide +kernel) c653tll_closed c653tlr_closed
theorem c653trl_closed : every (GhostNGram.checkLocal c653M c653S 2) c653trl.values = true := by
  decide +kernel
theorem c653trr_closed : every (GhostNGram.checkLocal c653M c653S 2) c653trr.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 111111715) c653trl c653trr (by decide +kernel) c653trl_closed c653trr_closed
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 2) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91552542) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 229095287
noncomputable def c654tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc33f30ccc030330cccc30c0c0f030000c0000003000c0300300c
noncomputable def c654tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3dc00f733313ccc7f33130cc7c331c00c40331c0cc43331
noncomputable def c654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c654tll c654tlr
noncomputable def c654trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cbfcf2f33c83cf2cf3c80cf2c33c8c0f2003cb00f2f03c8ccf2
noncomputable def c654trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c3f030cfcfeff3f8c003f33f83cfe033fb0cfe333fb3cfe
noncomputable def c654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c654trl c654trr
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c654t⟩
theorem c654tll_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tll.values = true := by
  decide +kernel
theorem c654tlr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tlr.values = true := by
  decide +kernel
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c654tll c654tlr (by decide +kernel) c654tll_closed c654tlr_closed
theorem c654trl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654trl.values = true := by
  decide +kernel
theorem c654trr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654trr.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c654trl c654trr (by decide +kernel) c654trl_closed c654trr_closed
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 2) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 235495287
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe2ae1ae6f148ab86c900000008a04ee50002a9d4c94000aa740770055c288a6401570a24a3800010000000000401ca38000100000e0009c52f148002954
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x77000050b8a64000142ef1b8ab88b605e2015538a37880554e205e35c36e9a378d70dba64c940000e08000004538200015c36e7800b8ab88b6
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023544394626) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x157001540010000), (unpackWindows 11 3 5 0x178dc00bc5328de20bc4077264a3b9578a40038000), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 2) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023544394626) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 245095287
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b100009e740765173a2000000008a040002e22281000e0009850003ae22614000000004018838000100000145c4400076004fa20
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d945c502cec43e8b9c63b113a2e718076000040b00011114e080003e8b89e000eb9d16c4ec4000038200000114e080004e8b89e
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 949962161) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x173a09f4a2e745c4027ce8b7d16b8880010000), (unpackWindows 4 3 5 0x1d876200038000), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 2) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 949962161) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 254695287
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x166d718c077000050b000166d708c00c46cdad600011b3667800446cdace000166cd00cee500003823b94000a2740038a366b901dc0146ca00000000100728e0000400003800271400000008a040000045382
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xa3600a31b340010000), (unpackWindows 4 3 5 0x1dc77280038000), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 2) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
