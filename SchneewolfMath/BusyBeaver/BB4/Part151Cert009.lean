import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c645M : Machine 4 := unpackMachine4 1063068677
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc40f130c7c31c3c4cfcf3c0c3cc3c0030f0c00f033c3cfc
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033c3f8033f0fbc02c0f80feff373cd3f37ccd3034ccd0f37002
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 1066268677
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303303fb0fef008fcdff34c3e0f340f1c3c7cf000c0cf030f33cd
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 1075868677
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f133f3cfc3ff0ff0ffc3cf000c0cf00fc0c3c
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb033f3f83fecffbc3e03fbfcd0f34fcdf00b0fe
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 1079068677
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff103c4cf1f3c7c3c33f3cf000c0cf030f3cfc
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fec0cf03ef0f80fe3f37fcd3337ccd0f37c02
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 2304676677
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f033033cc023f37fcdf0083cd03c70f100f003033c3cf030f33cd
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 8704676677
noncomputable def c650tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c033000c0c30f0c0f30
noncomputable def c650tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf3340f1ffc0c3c3cf00cd
noncomputable def c650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c650tll c650tlr
noncomputable def c650trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf033cccfcc2ff37c02fc0bfc2
noncomputable def c650trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f003f00f0c3c0cf
noncomputable def c650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c650trl c650trr
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c650t⟩
theorem c650tll_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tll.values = true := by
  decide +kernel
theorem c650tlr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tlr.values = true := by
  decide +kernel
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c650tll c650tlr (by decide +kernel) c650tll_closed c650tlr_closed
theorem c650trl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650trl.values = true := by
  decide +kernel
theorem c650trr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650trr.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c650trl c650trr (by decide +kernel) c650trl_closed c650trr_closed
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 9984676677
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc0cc0cfff343cd3f37c02fcc43313cc7cf000c0cf030f00f1
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 15104676677
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff008fcdff370330f340f1c3c7cf000c0cf030f33cd
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 16384676677
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ffff373cd3f37c0230340f1c3c7cf000c0cf030f03cd
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 24064676677
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ff3f0bc020f0bfc23f340f10f37cf000c0cf030f3fcd
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 2304692677
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3281000a04d5cb6ebba6ae5ecbae49abb6c011926aedb0046e9ab97b24cc8009a985c98000329000026ae89400000000600002800058c01560026a623260000ca4
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2eb900096570464002595cab300004838dd604d64e8008813593a664c000120c055800030293320000c0972601357658dd7576ef24008d5dbbc98c9804d5d95775813593a
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612179160009) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26a9ab80048000), (unpackWindows 13 3 5 0x4999046f75dc1195d720023193172646eb5dd602ac0028000), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 2) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612179160009) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 3584692677
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c430f13fcf00f3c0fcf3ff3c3c0f3f0f00c0f3c030000c0c0303c3c3f03c
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cff033ff3c20cf08f3c2f00cff3cd3c00833cdfc3c7000d3cf37f002
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 2) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 8704692677
noncomputable def c657tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c033000c0c30f0c0f30
noncomputable def c657tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10334f3cffc0c3c0cf3f3c
noncomputable def c657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c657tll c657tlr
noncomputable def c657trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08cc2f30bc020f34fcdff37f02
noncomputable def c657trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33f3f3c0cf333c3cf00f
noncomputable def c657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c657trl c657trr
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c657t⟩
theorem c657tll_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tll.values = true := by
  decide +kernel
theorem c657tlr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tlr.values = true := by
  decide +kernel
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c657tll c657tlr (by decide +kernel) c657tll_closed c657tlr_closed
theorem c657trl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657trl.values = true := by
  decide +kernel
theorem c657trr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657trr.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c657trl c657trr (by decide +kernel) c657trl_closed c657trr_closed
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 9984692677
noncomputable def c658tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c658tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337f3103c7c313cf3f3c30c4f31
noncomputable def c658tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c658tll c658tlr
noncomputable def c658trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08cc2f30bc020f34fcdff37f02
noncomputable def c658trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33f3f3c0cf333c3cf00f
noncomputable def c658tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c658trl c658trr
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c658t⟩
theorem c658tll_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tll.values = true := by
  decide +kernel
theorem c658tlr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tlr.values = true := by
  decide +kernel
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c658tll c658tlr (by decide +kernel) c658tll_closed c658tlr_closed
theorem c658trl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658trl.values = true := by
  decide +kernel
theorem c658trr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658trr.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c658trl c658trr (by decide +kernel) c658trl_closed c658trr_closed
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 11264692677
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc023f37fcd03c4f3cfcf03cd30f0ff0ffc0cf000c0330f3c033c
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03f0f3cfcf30fc0ccfc2ff08cc23c0bf02f30b333
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 15104692677
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00ccc0ff0cf0b33cd3c00b33c2003c40f3c33cf0303c000c0f0f0cc0f033cd
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 2) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 21504692677
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd03c4f3cfcf03cd30f0ff0ffc0cf000c0330f3c033c
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03fc3cf3f3ccfffc2c0cfcc2fc08cc23f0b333
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 24064692677
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd03c4f3cfcf03cd30f0ff0ffc0cf000c0330f3c033c
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03fc3cf3f3ccfffc2c0cfcc2fc08cc23f0b333
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 1024700677
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc310cfc03ff00c0f0f0f0000c03f300c3c03cf0
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0330cf340fcd3c0080ccd03cc400f103c3403cd
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 2) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 1027908677
noncomputable def c664tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3cf0f3ff0cfc0ff0c0f0cf0f3c00f000c3030c3c03f0
noncomputable def c664tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff133c7cf10fc7ffc03c73fc33f3cfc3ff30f1
noncomputable def c664tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c664tll c664tlr
noncomputable def c664trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0ecc08f02fc08c02f008fcd0f373cdff34302
noncomputable def c664trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f3c0cc0f3c3cfcce3f3bf0ecc38f0e333bfce
noncomputable def c664tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c664trl c664trr
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c664t⟩
theorem c664tll_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tll.values = true := by
  decide +kernel
theorem c664tlr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tlr.values = true := by
  decide +kernel
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c664tll c664tlr (by decide +kernel) c664tll_closed c664tlr_closed
theorem c664trl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664trl.values = true := by
  decide +kernel
theorem c664trr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664trr.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c664trl c664trr (by decide +kernel) c664trl_closed c664trr_closed
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 1031108677
noncomputable def c665tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f0ff0ffc0c3cf3c03f000c0c3033c33f0
noncomputable def c665tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334ff1ffc700dc3c43f1fff303103c73f1
noncomputable def c665tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c665tll c665tlr
noncomputable def c665trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f02f038302cc08f02ff34c020f373cd3f37c02
noncomputable def c665trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3f33bfcecc38f0efc3b033
noncomputable def c665tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c665trl c665trr
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c665t⟩
theorem c665tll_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tll.values = true := by
  decide +kernel
theorem c665tlr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tlr.values = true := by
  decide +kernel
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c665tll c665tlr (by decide +kernel) c665tll_closed c665tlr_closed
theorem c665trl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665trl.values = true := by
  decide +kernel
theorem c665trr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665trr.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c665trl c665trr (by decide +kernel) c665trl_closed c665trr_closed
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 1043908677
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd0c0f03c3c003c4fcf0000c00c303c3c0fff0
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff3f30cfcf33f0fcc0f0e3c008fc023fc0bc033
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 2) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 1047108677
noncomputable def c667tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff00c0f0fcf000fc0f3f00ccc03f30000c030300f0c0f0f0
noncomputable def c667tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3334330d0fc3400cd030c400f10cff03ffc000c40ff1
noncomputable def c667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c667tll c667tlr
noncomputable def c667trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcce3cf380c0e03c38f0ce00c08f3020ff34f0023f008ff02
noncomputable def c667trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fcc0cf3f33cfc3f3f3ccc00f3f00cfcc33f0ccfc0f3
noncomputable def c667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c667trl c667trr
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c667t⟩
theorem c667tll_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tll.values = true := by
  decide +kernel
theorem c667tlr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tlr.values = true := by
  decide +kernel
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c667tll c667tlr (by decide +kernel) c667tll_closed c667tlr_closed
theorem c667trl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667trl.values = true := by
  decide +kernel
theorem c667trr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667trr.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c667trl c667trr (by decide +kernel) c667trl_closed c667trr_closed
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 2) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 1050308677
noncomputable def c668tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f0fff00c0f00cf0000c000f03c3c0fcf0
noncomputable def c668tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300800023c00833cd0f3f000f100fc43fcd
noncomputable def c668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c668tll c668tlr
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fcfcf33f0fcfcc33f00cc0c3303cccff0e3f0380f0e3c038ff0200038300e0f0380033
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64514) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c668t⟩
theorem c668tll_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tll.values = true := by
  decide +kernel
theorem c668tlr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tlr.values = true := by
  decide +kernel
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c668tll c668tlr (by decide +kernel) c668tll_closed c668tlr_closed
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 2) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64514) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 1059908677
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1fff00f1f3f3c3c33f0ffcffc03f03fc0cf000c3c30f3c0c3c
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0cc0f3f3f8f3efcfbffef0fbc020c08fcdf3343cdff3433e
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 1063108677
noncomputable def c670tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc30f3c3c33f3cf000c3c3033c03f0
noncomputable def c670tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc43f13fc4cf1fff3c3103c7cf1
noncomputable def c670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c670tll c670tlr
noncomputable def c670trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbc020c08fcd3337ccd0f37fcd
noncomputable def c670trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf03303cfcfe0cf8f3efcfbffe
noncomputable def c670tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c670trl c670trr
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c670t⟩
theorem c670tll_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tll.values = true := by
  decide +kernel
theorem c670tlr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tlr.values = true := by
  decide +kernel
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c670tll c670tlr (by decide +kernel) c670tll_closed c670tlr_closed
theorem c670trl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670trl.values = true := by
  decide +kernel
theorem c670trr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670trr.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c670trl c670trr (by decide +kernel) c670trl_closed c670trr_closed
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 1075908677
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcfbc0333c0f833cd3c0080f3e003c430fc0f3f00cf0000c0f0f00c0f003f1
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 2) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 8704716677
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd0c0f03c3c003c4fcf0000c00c303c3c0fff0
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff3ccfc3f3f3fcfc0333c008fc023fc0bcc33
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 2) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 24064716677
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f3c0080cc2f00cc00f1000c0f0f00c0f033cd
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0xf0c0), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 1027932677
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3c3c33f3cf000c303033c0c3c
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc02f038ffd33c7cf10ff7ffd
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 1031132677
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcc0c7cf000c0c3033c0c3c
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff7c02f03b3fd03f70fd0ff4ffd
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 1034332677
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc4cfcf3f00f133c3cf000c00f0c3c0c3c
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cf002f00bc0ecff4ffd3fc7ff10ff7ffd
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 1037532677
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec0cfffd0ff4ffdf008cfcf3f3cf000c0cf030f00f1
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 1043932677
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b033fff43fd3ff7c02f3f3c3c33f3cf000c0cf030f00f1
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 1047132677
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0f0cfcf3f3cf000c3c3033c0c3c
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff7c02f0383fdf0f4cfdf3f4ffd
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 1050332677
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f133f3cfc03c7cf000c00f033c0c3c
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033303bc0e00cfc023ff7ffd000800e
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 1059932677
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3c3c33f3cf000c3c3033c0c3c
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc02f0f8ffd33f7cfd0ff7ffd
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 1063132677
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31f0f0cfcf3f3cf000c3c3033c0c3c
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc02f0f8ffd33f7cfd0ff7ffd
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 1066332677
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ec0cfffd0ff4ffdf008cfcf3f3cf000c0cf030f00f1
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 1069532677
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cfc33f008ffdfff7c3e03c4cfcf3f3cf000c0cf030f03fd
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 1075932677
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ec0cfffd0ff4ffdf008cfcf3f3cf000c0cf030f00f1
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 1079132677
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc02f0f8ffdf3f43fdfff40f133f3cfc30f003033c3cf0f0f0cfd
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 1024740677
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033fff7c020ff4cfdf3f4ffd03c4c3cf0c4cf000c3c30f3c3c3d
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 1027948677
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccccef338c023ff7ffdf0083fd03c70f1c0f003033c3cf030f33fd
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 1031148677
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccccef338c023ff7ffdf0083fdc3c703d30f003033c3cf003c73fd
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 1034348677
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc70f1f3f00f10fc7cf030f30f000c00f033c0cfc
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0ccccec03bc0ef338002c008ffd0ff73fdfff7c02
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 1050348677
noncomputable def c691tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f0303c0f0f030fc3f3c0f3f0000c000f03c3c0fff0
noncomputable def c691tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc038f3023fc08000e00008f00200fc433fd0fff4fc02
noncomputable def c691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c691tll c691tlr
noncomputable def c691trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf38ff0e3c338fcce0cc38f30e030383c0e3f0383f0e
noncomputable def c691trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fcfc0f3f33cfc3f3f30cfc333000cfc033030cfcf33
noncomputable def c691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c691trl c691trr
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c691t⟩
theorem c691tll_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tll.values = true := by
  decide +kernel
theorem c691tlr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tlr.values = true := by
  decide +kernel
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c691tll c691tlr (by decide +kernel) c691tll_closed c691tlr_closed
theorem c691trl_closed : every (GhostNGram.checkLocal c691M c691S 2) c691trl.values = true := by
  decide +kernel
theorem c691trr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691trr.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c691trl c691trr (by decide +kernel) c691trl_closed c691trr_closed
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 2) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 1059948677
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec0cfc023ff7ffd33fbc3c03c7cf000c0cf030f03fd
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 1063148677
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec0cfc023ff7ffd33f80f1f0f7cf000c0cf030f03fd
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 1066348677
noncomputable def c694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec0cfc3efff7c0233f80f10ff7cf000c0cf030f0ffd
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c694t⟩
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  decide +kernel
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 1075948677
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333fbcfefff43fd3ff7c02fff03fc3ff3cf000c0cf030f00f1
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 1079148677
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fb033fff7c0233f80f10ff7cf000c0cf030f0ffd
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 2304756677
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f033333cc023ff7ffdf0083fd03c70f1c0f003033c3cf030f33fd
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 8704756677
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfdfcf033c3cf00f130f3cf000f3c3000c0c3033c3c3c
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc0cf00ff03fc02330bffd0ff4ffd300bcc2
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 15104756677
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc023ff7ffdc0cfc3c03c7cf000c0cf030f03fd
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 22784756677
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffff7c02c0cc0f10ff7cf000c0cf030f0ffd
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 1027972677
noncomputable def c701tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ccfc0ff0ffc3cf000c303033c03f0
noncomputable def c701tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cff0ffcfff3cfcf0f30fc33f03fc
noncomputable def c701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c701tll c701tlr
noncomputable def c701trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdffc43fdcff73f133c7cf10fc4ff1
noncomputable def c701trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f338fceff3bc0e300bc023038cce
noncomputable def c701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c701trl c701trr
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c701t⟩
theorem c701tll_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tll.values = true := by
  decide +kernel
theorem c701tlr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tlr.values = true := by
  decide +kernel
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c701tll c701tlr (by decide +kernel) c701tll_closed c701tlr_closed
theorem c701trl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701trl.values = true := by
  decide +kernel
theorem c701trr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701trr.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c701trl c701trr (by decide +kernel) c701trl_closed c701trr_closed
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 1031172677
noncomputable def c702tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ccfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c702tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ffcf3f03fccff3ffc
noncomputable def c702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c702tll c702tlr
noncomputable def c702trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703dcfc4ff1ffc40fd
noncomputable def c702trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccfceff38ccefff7c02f03bcce
noncomputable def c702tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c702trl c702trr
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c702t⟩
theorem c702tll_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tll.values = true := by
  decide +kernel
theorem c702tlr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tlr.values = true := by
  decide +kernel
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c702tll c702tlr (by decide +kernel) c702tll_closed c702tlr_closed
theorem c702trl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702trl.values = true := by
  decide +kernel
theorem c702trr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702trr.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c702trl c702trr (by decide +kernel) c702trl_closed c702trr_closed
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 1034372677
noncomputable def c703tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f33f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c703tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f13ff3ffcf3f03fccff00f1
noncomputable def c703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c703tll c703tlr
noncomputable def c703trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bc02003b00efff40020ff73fd3ff7002
noncomputable def c703trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333f3bfce00cc3cec338ccef33b3ce
noncomputable def c703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c703trl c703trr
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c703t⟩
theorem c703tll_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tll.values = true := by
  decide +kernel
theorem c703tlr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tlr.values = true := by
  decide +kernel
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c703tll c703tlr (by decide +kernel) c703tll_closed c703tlr_closed
theorem c703trl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703trl.values = true := by
  decide +kernel
theorem c703trr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703trr.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c703trl c703trr (by decide +kernel) c703trl_closed c703trr_closed
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 1047172677
noncomputable def c704tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f0fff00c0f00cf0000c000f03c3c0fcf0
noncomputable def c704tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f4003d0c0f400f10c3f03cfc03ff003f1
noncomputable def c704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c704tll c704tlr
noncomputable def c704trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf038300e3c038fc020cff43ffd3c008ff02
noncomputable def c704trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcfcf33f0fcfc0333fc3833ce0ff3bcc33
noncomputable def c704tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c704trl c704trr
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c704t⟩
theorem c704tll_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tll.values = true := by
  decide +kernel
theorem c704tlr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tlr.values = true := by
  decide +kernel
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c704tll c704tlr (by decide +kernel) c704tll_closed c704tlr_closed
theorem c704trl_closed : every (GhostNGram.checkLocal c704M c704S 2) c704trl.values = true := by
  decide +kernel
theorem c704trr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704trr.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c704trl c704trr (by decide +kernel) c704trl_closed c704trr_closed
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 2) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 1050372677
noncomputable def c705tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fc3ffc0303c0f0f00cf0000c000f03c3c0fcf0
noncomputable def c705tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300800023c00833fd03ff000f100fc43ffd
noncomputable def c705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c705tll c705tlr
noncomputable def c705trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ce3f0380f0e3fc38f00e3fc08000e0c0383c0e
noncomputable def c705trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcfcf33f0fcfcc33000cfc033030cc0f33
noncomputable def c705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c705trl c705trr
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64514) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c705t⟩
theorem c705tll_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tll.values = true := by
  decide +kernel
theorem c705tlr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tlr.values = true := by
  decide +kernel
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c705tll c705tlr (by decide +kernel) c705tll_closed c705tlr_closed
theorem c705trl_closed : every (GhostNGram.checkLocal c705M c705S 2) c705trl.values = true := by
  decide +kernel
theorem c705trr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705trr.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c705trl c705trr (by decide +kernel) c705trl_closed c705trr_closed
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 2) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64514) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 1059972677
noncomputable def c706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c43fc33f3cfc3ff03f030f0cf000c3c30f3c3c3c
noncomputable def c706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb03333fbcfe3ffbffdf0083fd33f7cfd3ff7c3e
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c706t⟩
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tl.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tr.values = true := by
  decide +kernel
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 1063172677
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3103c4ffcf3f03fcfff03f030f0cf000c3c30f3c0cfc
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec0cfcfef0f8cfe3ff8ffdfff7cfdf0f4cfd0ff7c02
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 1066372677
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffc0fc0c3c00c0cf0f3c0cfc
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcfe3ffbffef00bc3e0ff4ffdfff4cfe
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 1075972677
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffc0fc0c3c00c0cf0f3c0cfc
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcfe3ffbffef00bc3e0ff4ffdfff4cfe
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 1079172677
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffc0fc0c3c00c0cf0f3c0cfc
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec0cccfef3f8ffefff7c02f3f43fd3ff7c3e
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 1027980677
noncomputable def c711tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f0c3cf0f3cf000c303033c303c
noncomputable def c711tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7ffcf3f33fc3ff00f1
noncomputable def c711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c711tll c711tlr
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccfceff38cce303bc0ef338c023ff7ffd0ff73f13fc7ff1cff7c02
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c711t⟩
theorem c711tll_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tll.values = true := by
  decide +kernel
theorem c711tlr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tlr.values = true := by
  decide +kernel
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c711tll c711tlr (by decide +kernel) c711tll_closed c711tlr_closed
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 1031180677
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1c3c4cf1c0c4ffcfff00f133f0c3cf0f0cf000c0c30f3c3cfc
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f33bfcef008ffdfff7c0e0ff40fdc3f7ff1cfc4ff1c0f73fd
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 1034380677
noncomputable def c713tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f0c3c33f0cf000c00f0c3c3cf0
noncomputable def c713tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4ff1ffc43f1fff00f1c3c73f1
noncomputable def c713tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c713tll c713tlr
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cffce00cc3cec33bccecf3bc0e003b00ec008ffdfff4002f0080ce
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c713t⟩
theorem c713tll_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tll.values = true := by
  decide +kernel
theorem c713tlr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tlr.values = true := by
  decide +kernel
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c713tll c713tlr (by decide +kernel) c713tll_closed c713tlr_closed
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 1047180677
noncomputable def c714tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff03c3c0c3f03cfc3cfc0fff0000c0f0f03f3c0303c
noncomputable def c714tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff43f3d003f40cfd0c0f43c3d003c403f103fc4333d
noncomputable def c714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c714tll c714tlr
noncomputable def c714trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c338fc0e3cc38ff0e3cc08ff020fff4f0023f008f00e
noncomputable def c714trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fcfc0f3f33cfc3f3f30cfc3333cf38ffcef00cfcf33
noncomputable def c714tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c714trl c714trr
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c714t⟩
theorem c714tll_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tll.values = true := by
  decide +kernel
theorem c714tlr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tlr.values = true := by
  decide +kernel
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c714tll c714tlr (by decide +kernel) c714tll_closed c714tlr_closed
theorem c714trl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714trl.values = true := by
  decide +kernel
theorem c714trr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714trr.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c714trl c714trr (by decide +kernel) c714trl_closed c714trr_closed
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 2) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 1050380677
noncomputable def c715tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfc0cff0303c0f0f030fc3f3c0f3f0000c000f03c3c0fff0
noncomputable def c715tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3023fc0800023c008fc020cff40ffd003c403f103fc43ffd
noncomputable def c715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c715tll c715tlr
noncomputable def c715trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0ce3f338f30e0fc38ff0e0f038fc0e0c038f00e03038330e
noncomputable def c715trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f3f3fcfcf33f03cfccf3030cfcc333ff380033f00cfc333
noncomputable def c715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c715trl c715trr
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c715t⟩
theorem c715tll_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tll.values = true := by
  decide +kernel
theorem c715tlr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tlr.values = true := by
  decide +kernel
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c715tll c715tlr (by decide +kernel) c715tll_closed c715tlr_closed
theorem c715trl_closed : every (GhostNGram.checkLocal c715M c715S 2) c715trl.values = true := by
  decide +kernel
theorem c715trr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715trr.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c715trl c715trr (by decide +kernel) c715trl_closed c715trr_closed
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 2) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 1059980677
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c4cfcf3f0ffcf3c0c3c00c3c3033c3c3c
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc3ef3fbffe3ff7ffd33f7cfd0ff7c02
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 1063180677
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcf0c40f1f3c0c3c00c3c3033c0cfc
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc3ef3fbffe3ff7ffd33f7cfd0ff7c02
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 1066380677
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcfefffbc023ff7ffdf0f83f13ff00f130f003033c3cf033f03fd
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 1075980677
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff0c3c00c0cf0f3c0cfc
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcfefffbc020ff4ffdfff7c3e
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 1079180677
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff00f10fc4c3c00c0cf0f3c0cfc
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcfefffbc020ff4ffdfff7c3e
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 1034388677
noncomputable def c721tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f3f0fc0c0f030fccc3f3c0f03c3c300f0000c000f0303c3f0f0
noncomputable def c721tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fdccff733f13cfc7f3f130fc7c3f1c03c403f1c0fc433f1
noncomputable def c721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c721tll c721tlr
noncomputable def c721trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f38c3ce0033b00ce00f38000e3c03bc002fcff400023c00bf00e
noncomputable def c721trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30033f00ccffcefff380033f3f383fce03f3b0fce33f3b3fce
noncomputable def c721tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246734) c721trl c721trr
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c721t⟩
theorem c721tll_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tll.values = true := by
  decide +kernel
theorem c721tlr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tlr.values = true := by
  decide +kernel
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c721tll c721tlr (by decide +kernel) c721tll_closed c721tlr_closed
theorem c721trl_closed : every (GhostNGram.checkLocal c721M c721S 2) c721trl.values = true := by
  decide +kernel
theorem c721trr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721trr.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246734) c721trl c721trr (by decide +kernel) c721trl_closed c721trr_closed
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 2) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 1050388677
noncomputable def c722tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f033fc0c0f03c3c0c3f0f3f003fc0f0f0000c000f03f3c0fff0
noncomputable def c722tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc08000e3f008f30203c083ffd000080ff1003c403f10cff4f002
noncomputable def c722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c722tll c722tlr
noncomputable def c722trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf380fce3fc38f0ce3f338330e3cc383c0e3c0380c0e3f0383f0e
noncomputable def c722trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcfcff3f33cc03f3f0fcfc333f3ccc0c33000cfc033f30cfc0f3
noncomputable def c722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c722trl c722trr
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c722t⟩
theorem c722tll_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tll.values = true := by
  decide +kernel
theorem c722tlr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tlr.values = true := by
  decide +kernel
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c722tll c722tlr (by decide +kernel) c722tll_closed c722tlr_closed
theorem c722trl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722trl.values = true := by
  decide +kernel
theorem c722trr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722trr.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c722trl c722trr (by decide +kernel) c722trl_closed c722trr_closed
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 2) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 1059988677
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff4f3fcfcff000f10c0f3f03c000c0f0f0fc3c033fc
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00cc3ffe3fffbfffe3c3fbf0fefcff4f002fc0080ffe
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 1063188677
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00ccf00203ff800f1000c0f0f00c0f033fd
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 2) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 1066388677
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc008f3fdfcff4f0020c0f000f1000c0f0f0fc3c033fd
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00cc3ffe3fffbfffe3cffbf3fe3c3fbf0fe0cff80ffe
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 2) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 1075988677
noncomputable def c726t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03303ff8fffe3c3f833fd3c008f3fe003c433fc0fff00ff0000c0f0f00c0f00ff1
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c726t⟩
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  decide +kernel
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 1079188677
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03303ff8fffe3c3f83ffd3c008f3fe03fc43ffc003c4303c000c0f0f00cff033fd
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 8704796677
noncomputable def c728tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff00c0f0f0f03f3c0f3f03ccc00f30000c0f0303f0c0ff30
noncomputable def c728tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc023cc0833fd0fff4f002033c430fd0ccf03f3c003c43cfd
noncomputable def c728tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c728tll c728tlr
noncomputable def c728trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccf3f0fcfc333f3ccfc0f33ff0bc0333c308fcc23cf0bcc33
noncomputable def c728trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f3c03cff0f3c0fcff3c3fc0cff003fcc0ff0c3fcccf
noncomputable def c728tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249843) c728trl c728trr
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65282) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c728t⟩
theorem c728tll_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tll.values = true := by
  decide +kernel
theorem c728tlr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tlr.values = true := by
  decide +kernel
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c728tll c728tlr (by decide +kernel) c728tll_closed c728tlr_closed
theorem c728trl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728trl.values = true := by
  decide +kernel
theorem c728trr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728trr.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249843) c728trl c728trr (by decide +kernel) c728trl_closed c728trr_closed
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65282) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 16384796677
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffcf002f00cc00f1000c0f0f00c0f033fd
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 2) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 24064796677
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0fc2f00cc03ff003c433fd000c0f0f00c0f0f002
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 2) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 3712692677
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c700f1cccf3f33cc00c7c3300c0f00330000c03030c0cc0333c
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c033f003cf0023c30bf0c2ff3c400cdc33c7ccf13f3c700cd
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 2) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 3712708677
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0b3023c0bc02000b0020c080cdc3c400d00c403030c0c3c03c70cd
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc03c0cfc3cf03303cc00fff0b3c23f0bcc2c308cc20f08033
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 3712716677
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c20330800cdc0334f002c00c400f1000c030300c0f300f1
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c3fc00f00c3f030f00ccf0333f3308fcc2f00cfc333
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199874) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199874) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 3712788677
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02030803d03f70fd00c40f100c0c3030f30f1
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f033003f00fcf08fc2330bcc20f0bfc2
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 3712796677
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c203f0800fdc03f4f002c00c400f1000c030300c0f300f1
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3fc00f00f3f03cf00fcf03f3f3f08ffc2f00cfc3f3
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200642) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 2) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200642) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 8832692677
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd3337f3c0cf0f3c03c4f30fcc3c3000c0c300cc0c3c
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3f0cfcccf0f3c03cfc2ff08cc2f00bf02f30b033
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 8832716677
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c08c02f008ccd03c40cdf337c3c00f0c3c3cc003030c3c30fcc0f3c
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cf0ffc3c30f003f00fcc3f333c0cc3333f080c2330bcc2ff0b0f3
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 8832796677
noncomputable def c738tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f3030f033000c0c30f0c0f30
noncomputable def c738tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330bc02fc08cfdfcf00f103f7cfd
noncomputable def c738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c738tll c738tlr
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cfcc3c0cf0f3f3f3c3cc3f3c0cc3c23f0bfc2cccf00f
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c738t⟩
theorem c738tll_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tll.values = true := by
  decide +kernel
theorem c738tlr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tlr.values = true := by
  decide +kernel
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c738tll c738tlr (by decide +kernel) c738tll_closed c738tlr_closed
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 10112692677
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fcc2c0cfc023337ccd330bc31fcf0c310cf0030f0c0c3c3cf00f1
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 10112716677
noncomputable def c740tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c7ff030f0f3c3cc3f3000c0c30f0c3cf0
noncomputable def c740tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff340cd3337ccd0034c0d3cc7f3103c7c0d
noncomputable def c740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c740tll c740tlr
noncomputable def c740trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3cc033c0cc333f308fc2fc080c2330bfc2
noncomputable def c740trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cf0ffc3f0cff03c30f003f00f303f30f
noncomputable def c740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c740trl c740trr
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c740t⟩
theorem c740tll_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tll.values = true := by
  decide +kernel
theorem c740tlr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tlr.values = true := by
  decide +kernel
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c740tll c740tlr (by decide +kernel) c740tll_closed c740tlr_closed
theorem c740trl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740trl.values = true := by
  decide +kernel
theorem c740trr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740trr.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c740trl c740trr (by decide +kernel) c740trl_closed c740trr_closed
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 10112796677
noncomputable def c741tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c7ff030f0f3c33c3cf000c3c30fcc0ff0
noncomputable def c741tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd0cf4f3d3cc7f3103c7f3d
noncomputable def c741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c741tll c741tlr
noncomputable def c741trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f30fcf033cccc0f30f08fc2fc08cc2f30bfc2
noncomputable def c741trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccfc03f30f033fccf
noncomputable def c741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c741trl c741trr
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c741t⟩
theorem c741tll_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tll.values = true := by
  decide +kernel
theorem c741tlr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tlr.values = true := by
  decide +kernel
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c741tll c741tlr (by decide +kernel) c741tll_closed c741tlr_closed
theorem c741trl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741trl.values = true := by
  decide +kernel
theorem c741trr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741trr.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c741trl c741trr (by decide +kernel) c741trl_closed c741trr_closed
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 12691844677
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc2ff08cc2f00bf02f308f3cfcf0c3c00c03300cf00f1
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3f0cffccf0f3c03fc33cccf033333bcce30ccf33
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 12723844677
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f008ffcfff00f133f3cfc00c03f030f03fc
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33c03fffec0ccc3333fbcfef30bc3e03f8ffe
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 15232692677
noncomputable def c744tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8ce7cbd0015601f2f800558e7cbd0002239f2f40055ce7cbd0000a0001630002f2ee58c0000000060178d80001800001cbb860000072ee894
noncomputable def c744tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3e5dcb6346ce739f00000000ca040005dc32815d1a39ce7c23468e739f08d1a000e7c174680739f08d1a01ce7c1746ce739f0
noncomputable def c744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599472679408) c744tll c744tlr
noncomputable def c744trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x558009c1a01563e5e8e80004f977452af0000f9b40558000302046839cf8d4aba4e73e352ae801cf8d411a0073e352ae839cf8d411a4e73e35
noncomputable def c744trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x46939f1b7caba0e7c6df046839f1b7caba4e7c6df2af0000369caba007c6df01573e5e8e8008cf97a3a2acc000120c11a007c6df
noncomputable def c744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2298051130) c744trl c744trr
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754546477) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x139f073e007c9f2e3e5e7398e7300e7cbb80018000), (unpackWindows 7 3 5 0x55e011a1574002202ac0028000), c744t⟩
theorem c744tll_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tll.values = true := by
  decide +kernel
theorem c744tlr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tlr.values = true := by
  decide +kernel
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599472679408) c744tll c744tlr (by decide +kernel) c744tll_closed c744tlr_closed
theorem c744trl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744trl.values = true := by
  decide +kernel
theorem c744trr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744trr.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2298051130) c744trl c744trr (by decide +kernel) c744trl_closed c744trr_closed
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 2) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754546477) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 15232708677
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bf02f008302cc0b0f10334c3c00c0c3003c70cd
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0f3c3cf03f3f0bfc2f3083c2cf0b033
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 15232788677
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc203f70fdf0080f100c0c3030f30f1
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fffc20f0b3c23f0b033
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 16512692677
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4f3cfcf033c00c3c3030f333c
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcc2c0cfc02c3c4ccdf334cc2
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 16512716677
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f133c7cf1f0f0c3100c3c3030f00f1
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cff033f008cc2f30b03f
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 16512796677
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f4c3100c3c3030f00f1
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff03f330bcc2c0cc3ff
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 21632660677
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400df3c0c3c00c0c3033c0031
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f330bcc2c0cffcd0f373cd3f37c02
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 21632692677
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd03c4f3cfcf03cd30f0ff0ffc0cf000c0330f3c033c
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03fc3cf3f3ccfffc2c0cfcc2fc08cc23f0b333
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 21632700677
noncomputable def c752tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c0c303cc3cf0
noncomputable def c752tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d0cc40f10037c0d
noncomputable def c752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c752tll c752tlr
noncomputable def c752trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08cc2f30bc020f34fcdff37f02
noncomputable def c752trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ff3f3c0cf333c3cf03f
noncomputable def c752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c752trl c752trr
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c752t⟩
theorem c752tll_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tll.values = true := by
  decide +kernel
theorem c752tlr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tlr.values = true := by
  decide +kernel
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c752tll c752tlr (by decide +kernel) c752tll_closed c752tlr_closed
theorem c752trl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752trl.values = true := by
  decide +kernel
theorem c752trr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752trr.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c752trl c752trr (by decide +kernel) c752trl_closed c752trr_closed
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
