import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c586M : Machine 4 := unpackMachine4 1054751357
noncomputable def c586tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf1003c730f1cccc403310ccc73f31cc0c40ccc3333000cc000c00cf0303333c31
noncomputable def c586tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3733cd0f33430cdcc3373ccd0fc34330dccc37300dccfc73ff1cf0373f0d
noncomputable def c586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c586tll c586tlr
noncomputable def c586trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30e30038cc0e03fc803f230fc8cff2033c8cf32303c8cc32cff34c03230cc8ccf2
noncomputable def c586trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f330cccf3c3300ccf3333cc0cccfce0c0ccccce303380cce30f383c33
noncomputable def c586tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c586trl c586trr
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c586t⟩
theorem c586tll_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tll.values = true := by
  decide +kernel
theorem c586tlr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tlr.values = true := by
  decide +kernel
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c586tll c586tlr (by decide +kernel) c586tll_closed c586tlr_closed
theorem c586trl_closed : every (GhostNGram.checkLocal c586M c586S 2) c586trl.values = true := by
  decide +kernel
theorem c586trr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586trr.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c586trl c586trr (by decide +kernel) c586trl_closed c586trr_closed
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 2) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 1054751377
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0fc4ff133340f100c00f00330cf1
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cf38c330ccf0ce0fcb00ecc383ce
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 1054751397
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3330cc333c33b00ecc3b3ce3f343f133340cc00c00f003c43f2
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 1054751437
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3333343f2c0380fc00c3c3030f00f1
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 1054751457
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3400f10c037300d033f0ccfc000c000fc303f33031
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccc3033cc0cc333300fc8c00e0c334c032303c8c0ce
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 2) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 1054751537
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccf33c33b00ecc3b3ce3f343f133340fc00c03f003c43f2
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 1054751557
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc333ccf0cec03b30ecf38ccd3f340f100c00fc0fc43f2
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 1054751577
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc330fcb00e03c403003f0ccd
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 1054751597
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f330ccf33c33b00ecc3b3ce3f343f133340fc00c03f003c43f2
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 1118751217
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33003b00e00ccccd00c00f103343f2
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 1182751217
noncomputable def c596tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0373c0dcf3c733f1cffc73f31003c73c31000c33031cccc730f1
noncomputable def c596tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c8c332ccf373fcd300cb30cd0f3373f0dccc343f0d0c3373ccd
noncomputable def c596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c596tll c596tlr
noncomputable def c596trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x338c0ce33038c30e33c38c3f233fc8ccf2303c80cf200fc8c00e
noncomputable def c596trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccf3f3300ccc3333ccccf30330f0cccfce33338c3ce0c0cf3c33
noncomputable def c596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c596trl c596trr
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c596t⟩
theorem c596tll_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tll.values = true := by
  decide +kernel
theorem c596tlr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tlr.values = true := by
  decide +kernel
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c596tll c596tlr (by decide +kernel) c596tll_closed c596tlr_closed
theorem c596trl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596trl.values = true := by
  decide +kernel
theorem c596trr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596trr.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c596trl c596trr (by decide +kernel) c596trl_closed c596trr_closed
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 2) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 8926751217
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc03b30e30ccccd00c033003c43f2
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 21726751217
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc0ffcf3b30ec338c330fc8ccd3f340f100c03f00fc700e
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 37151217
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03e3fc83f2cfcbff233340cdc3340f100c0c30c3c7ccd
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 2670751217
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf200cb032333700df037ccd33c40f1c3c703100c303030c7cf1
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf303cccffffb3fe3ff8c03c3fb03e03f8ff20fcb3f2ffc83fe
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 3950751217
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8ccdf3343f2c3c4cf100c303003c7cf1
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffff8c03333f3feffcb03e0ff8ffe
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 5230751217
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8ccdf3343f2c3c4cf100c303003c7cf1
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc03c03cccf3ffbffec0f83fecff8003
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 9070751217
noncomputable def c603tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34cf1f3c40f100c303030c70f1
noncomputable def c603tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf334f0d303430dcc37f0d
noncomputable def c603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c603tll c603tlr
noncomputable def c603trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fbff2c0fb3f203cb0f20fc8ff2
noncomputable def c603trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333fffe0ffb3fe3ff8c03
noncomputable def c603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c603trl c603trr
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c603t⟩
theorem c603tll_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tll.values = true := by
  decide +kernel
theorem c603tlr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tlr.values = true := by
  decide +kernel
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c603tll c603tlr (by decide +kernel) c603tll_closed c603tlr_closed
theorem c603trl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603trl.values = true := by
  decide +kernel
theorem c603trr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603trr.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c603trl c603trr (by decide +kernel) c603trl_closed c603trr_closed
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 15470751217
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f2f337c0d333703233c40f1c3c4c3100c3030f0c7cf1
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffffe300fc3fcffbcfe0ffb0fec0f80fe33f8ffe
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 16750751217
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8ccdf3343f2c3c4cf100c303003c7cf1
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc03f00ccffcff8ffec0fbc3e0ffbffe
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 18030751217
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8ccdf3343f2c3c4cf100c303003c7cf1
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccff3ffbffec0f83fecff8c03
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 21870751217
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f23f37fcd0f34ccdf3373cd0334cf1f3c40f100c3030c3c70cd
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff300cffefff8c3f0ff80fec3f803e3fcbff2c0fb3fe
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 23150751217
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8ccdf3343f2c3c4cf100c303003c7cf1
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff8c0333ff3feffcb03e0ff8ffe
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 14254751217
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc0d3337ccd30c40f100c3c30c0c70f1
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0fec3f8c033fcbff2f3c83f2cfcb03e
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 14318751217
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ccdf3340f100c3c3030c70f1
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe300f03ecfc8ff2ffc80fe
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 302751217
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003300f03e3fcbff2000fccd0fcb0f100c00f133373f2
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 430751237
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e300cff20fcb3f2ffcb0f1333700c00c000c03c7ccd
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 430751337
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f300300fc8003e300f800f100334000c000c030303003030cd
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 2) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 430751397
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00cc03e0000c3003003c430cd000c0000c3003003f2
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 430751437
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703c00c0c3000f00f1
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0f8ff2f3343f2cfcbff2
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 430751497
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e300cff20fcb3f2ffcb0f1333703c00c003c03c7ccd
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 430751597
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd003c40cf10c334033c000c00330300f0c33c
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30c0cc30f30c30c3300f8c33ecc00f30c3
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 14574751217
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd003700d33340f100c3c3030c70f1
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fe300fff20fcb3f23fcb03e
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 558751217
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c033fcbff200fbccd0fcb0f100c00f133373f2
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 1902751217
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03f03e3fcbff2300fccd0fcb0f100c00f133373f2
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 8302751217
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00f300f83003cc00c30cd00fc800f1000c0303000334003e
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 14702751217
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd33370f100c0c3003c40cd
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0300fc03ecfc8ff2ffcb03e
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 750751217
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c33cfc8ff2ffc8ccdf3340f100c3c30c3c43f2
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 14894751217
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe30cf03e3fcbff233f83f23337ccd03c4030f0c3c31c3c73f2
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 14958751217
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340f100c3c30f0c70f1
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30cf03ecfc8ff2ffc8cfe
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 942751217
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc333fcbff2c0fbccd0fcb0f100c00f133373f2
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 1070751237
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c333fc83f2cfcbff233340f1c3c40cc00c000cc333ccd
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 1070751277
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33ffcb3f23fc803ef3370f133370cc00c00cc03c43f2
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 1070751337
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33343ccd033c4cfcc003c430cd30f30c0cc00f300f30000c033300fcc00fcc
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff30cfcc3cf3cf3cf33f30c3cccf3ecc0ccc33e300f8033e03cfb30f3
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 2) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 1070751437
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33ffcb03ecfcbccd0fc8ff2c3c70fc03c4c3c00c3c3003f0ccd
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 1070751477
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334cfc00c00fcc3f3cfc
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cf03ecfc8ff2ffc8c3e
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 1070751577
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e30ccff20fcb3f2ffcb0f133370fc00c00fc03c7ccd
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 1134751217
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33ffcb3f23fc803ef3370cd33370f100c00f103343f2
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 15278751217
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc3f8c33c0f8ff2ffc80fe0fc8ccdf3340f100c3c30c3c73f2
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 8942751217
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cf80f3e300f83ccd00fc8033e0c33400f1033c40f30000c033300fcc00ccd
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3ccfcf00f3f3ff33033cc3cfccfcf3cf30cfcf30f3cc0cc30f30f3cc3ff3
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 53151217
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fec3f83fec0f8fcd0fc80fe33340f10fc43f000c0cf03fc03cd
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 126751237
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30fff2cfc8ff2c0f8ccdf3340f100c300cc3c43f2
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 126751257
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb032333400d3037ccd03c403130c40cc00c300cc3330f1
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0ffc30f0ccc3f30f3c303fbff2c0fb3f2c3c83f23fcb0fe
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 126751277
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfcbccdc3c4ccd00cb0cc30c700c00c000c03300f1
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c3330fcc3cf0f0fe030f03effc803e03fb0c3
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 126751297
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3c0f8ff2ffc80030fc8ccdf3340f100c300cc3c73f2
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 126751337
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc30fc803ec0f80f1033400c00c0c30c030ccd
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 126751357
noncomputable def c642tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc43c31cf0c4303130f30cfcccc0c40ccc00330c0cc30c30003030030cc0c33c30cccc
noncomputable def c642tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3373f0d0c337330dcf034330d0fc373ff1cf3c733f1003c733310fcc73f31cc3c7300d
noncomputable def c642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c642tll c642tlr
noncomputable def c642trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cf8c03e330f8c3f2333c803f233fc8c0f230cc8cf32300cb3ccdccf373fcd330c80cf2
noncomputable def c642trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc3ccf0c3fc300f0c3cc3cf30c33c30c30cc3fe33ff80cfe003f8c0fe333fb30c3
noncomputable def c642tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c642trl c642trr
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c642t⟩
theorem c642tll_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tll.values = true := by
  decide +kernel
theorem c642tlr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tlr.values = true := by
  decide +kernel
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c642tll c642tlr (by decide +kernel) c642tll_closed c642tlr_closed
theorem c642trl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trl.values = true := by
  decide +kernel
theorem c642trr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trr.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c642trl c642trr (by decide +kernel) c642trl_closed c642trr_closed
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 126751397
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c43f1cf330cc0f300f1c0303f0cfc00f000c3030c3c00cc
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0cf03300c303330f0fe0ff83f23334fcdc0fb3fe
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 126751437
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc0f00f100c0c3000f30f1
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330c03ecfc8ff2ffcb03e
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 126751457
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83f23034ccdf334c3103c40fc00c303cc3f30f1
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0fcc30f0f3c303fb0fe3fcbff2c0f8cc3
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 126751537
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc70fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0c3fecff8cc3c0f80fe0f34fcd0fcb0fe
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 126751557
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f1c3f03fc00c303c03f33fc
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cff8cc30f0f0fe3f343f2c0f83fe
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 126751577
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbccdf034ccdc0c8c3103c40fc00c303cc3f30f1
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3f30c3c3cf0c0fec3fbff2cfc8ff2c0f8cc3
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 126751597
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30fcb03e03c4030c0f0ccd
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 190751217
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfcbccdc334ccd00c800dc0340f100c0c31c3c40cd
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c3330fcc3cf0f0fe030f03effc803e03fb0c3
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 254751217
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc0f8cc3333403003c43f2
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 1598751217
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c03f03e3fcbff2330fccd0fcb0f100c00f133373f2
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 7998751217
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00fc0f80c3330cccd0fc80f100c0c30033403e
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 14398751217
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8ccdf3343f2c3c40cd00c0c3003c70cd
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f330fcc300fc0c3ffc803ec0fb0c3
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 20798751217
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2c0f8ccd0f34fcd3fc00f100c0cf00fc03f1
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff330c3c3c3f83fecff8fc3
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 446751237
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc3c3f83f2c0fb3fe33340f10fc43f000c00f00c30fcd
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 446751257
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30fcb03e03c40300c30ccd
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 446751277
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c33c3300f800f200fc8c0fe0c33400f10c0340f0c000c0030ccc0c4c032
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 2) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 446751297
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330f03eccf80c303c4ccd00c03300c303f2
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 446751337
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330f03eccf8ccd00c030c03c43f2
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 446751357
noncomputable def c661tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc73c31cccc73031000c0030c03c300c31
noncomputable def c661tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3343c0d0c3373ff1cc3c73cf1ccfc4300d
noncomputable def c661tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c661tll c661tlr
noncomputable def c661trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf8c03e330f800f2330c8c33233cc803f2
noncomputable def c661trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c3cc30cf0ccffe303f8ccfe30ff830c3
noncomputable def c661tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c661trl c661trr
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c661t⟩
theorem c661tll_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tll.values = true := by
  decide +kernel
theorem c661tlr_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tlr.values = true := by
  decide +kernel
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c661tll c661tlr (by decide +kernel) c661tll_closed c661tlr_closed
theorem c661trl_closed : every (GhostNGram.checkLocal c661M c661S 2) c661trl.values = true := by
  decide +kernel
theorem c661trr_closed : every (GhostNGram.checkLocal c661M c661S 2) c661trr.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c661trl c661trr (by decide +kernel) c661trl_closed c661trr_closed
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 2) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 446751377
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3203c4ccd3f34c3100c03300c30f31
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0f0fec0fb33e03fb3fe
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 446751397
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c0fb33e000cccd00c030c03c43f2
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 446751437
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd03c4ccd0f34ff000c033033c033c
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cff8cc30f0f0fec0fb33e03f83fe
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 446751457
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ff133340f100c03300cf0cf1
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0c3fec0fb33ec3fb3fe
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 446751477
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc337f0cd3c0373031003c7f00d3fcf3f33c0fcf0333c000c0033c3ccf3ff3c
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf0ff3c33c30fc0fe0c30ff0c3300f8f3f2fcfcbf0f20c3c8f0f200fcbc03e
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 2) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 446751497
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30fcb03e03c40300cf0ccd
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 446751537
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc3c3fb03eccfb3fe3f343f1333433c00c00f003c43f2
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 446751557
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330f03eccf8ccd00c033c03c43f2
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 446751577
noncomputable def c670tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3281000e000d854f1516f2aec8c545bcabb378380002813c5407cabb231501f2aec000000006000000132a9c01d407cabb007516f2aec
noncomputable def c670tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x56f00000e08f1896f25558c625bc95562ad8005c5d3c6207c955631881f25558ab600030f4003813255501e207c955407896f2555
noncomputable def c670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1008646229029) c670tll c670tlr
noncomputable def c670trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x78de558aa3c6379562a8f18be558aa8c62f9562a8003de558aa56f00016e78003be558aa00009954e08076000048e56f00001e58078be558aa
noncomputable def c670trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ab602de58cead800f9638ab6003e58cead80b79633c5402df72a31500b7dca01d40027728f15000fdca8c54003f7280038009933
noncomputable def c670tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411857270954) c670trl c670trr
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xb72de407c8099000f001200140018000), (unpackWindows 11 3 5 0x1156ceadab788c6278c4078c62a3c5403a80038000), c670t⟩
theorem c670tll_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tll.values = true := by
  decide +kernel
theorem c670tlr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tlr.values = true := by
  decide +kernel
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1008646229029) c670tll c670tlr (by decide +kernel) c670tll_closed c670tlr_closed
theorem c670trl_closed : every (GhostNGram.checkLocal c670M c670S 2) c670trl.values = true := by
  decide +kernel
theorem c670trr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670trr.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411857270954) c670trl c670trr (by decide +kernel) c670trl_closed c670trr_closed
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 2) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 446751597
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330f03eccf80c303c4ccd00c03300cf03f2
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 510751217
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c33c3300f800f200fc8c0fe0c334030d03c3400f1000c330310c034c032
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 2) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 574751217
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3f343320fc8ff100c00f133c4ccd
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0f3feccfb0fe0ff80c3
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 1918751217
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c30fcffb03ec3f8cc33f343f133343f000c00f003c43f2
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 8318751217
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f33e330c3f200c00f1333703e
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 14718751217
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf8fcd0fcb03e03c4ccd00c0cf03fc03cd
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330c3c33f0c003c3f83fecff8303
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 21118751217
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c33fcffb33ec3f8cc30fc8ccd3f340f100c00f00fc703e
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 766751257
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb032333700df037ccd03c703130c4ccc00c3c0cf3330f1
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcccf3f3cf3f303fbff2c0fb3f2f3c83f23fcb0fe
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 766751277
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320fcb0f13337ccdf330c3100c3c0c33300f1
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303fb0fe3fcbff2c0f8cf3
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 766751297
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf0300f100c0c3030330f1
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf300fb03ecfc8ff2ffcb033
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 766751337
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf333343f2c0fbc0c00c000c30300f1
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 766751357
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccdfc34ccdcc37c0d0c34f0dc3c4c3103c4ccc00c3c0cf330c0d
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f3cf0fe33cc3f3c0f8ff2ffc83f203cb0f2cfc80fe
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 766751437
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3f2c0f8cf303c4ccd00c3c30f0f3ccd
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 766751497
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc3f2c0fbc3303c4ccd00c3c30f0f3ccd
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 766751537
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3fe33cf03e3334fcd0fcb0fe
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 766751557
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30fcb03e03c4030f0f0ccd
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 830751217
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcbccdc0c83f2c3c7c0d00c0c3103c4ccd
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3f8cf3ffcb03e03fbcf3
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 15038751217
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff03e33cfcf33337ccd00c3c3003c43f2
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 1086751237
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf333343f2c0f83cc00c000c03300f1
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 1086751257
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ccd0f34fcd03c43f100c03f00f300cd
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cccf30fcc3fec0f80fec3fb3fe
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 1086751277
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3fe03fb0fecff83f23334fcd03c40300fc03cc0fc703e
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 1086751337
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcf0fec0fb33ecff8ccd3f343cc00c033003c43f2
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 1086751357
noncomputable def c693tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c40f310fcc73f3130f300fcc000c00ff000f30cfcc
noncomputable def c693tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcd0cf3733cd0ff343ccd0fc3430cdcc3373ccd
noncomputable def c693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c693tll c693tlr
noncomputable def c693trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff8c0fe033f8ccfe33fc8c03e00fc8c3f203fc8cf3e
noncomputable def c693trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff30cfcf33f30ffcf3cf30c3cf30f30f3cc03f3
noncomputable def c693tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c693trl c693trr
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c693t⟩
theorem c693tll_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tll.values = true := by
  decide +kernel
theorem c693tlr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tlr.values = true := by
  decide +kernel
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c693tll c693tlr (by decide +kernel) c693tll_closed c693tlr_closed
theorem c693trl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trl.values = true := by
  decide +kernel
theorem c693trr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trr.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c693trl c693trr (by decide +kernel) c693trl_closed c693trr_closed
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 2) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 1086751377
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0fc4ff133340f100c03f00f30cf1
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fe0fcb03ec3fb3fe
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 1086751397
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30ccccf3c3fb03eccfb3fe3f343f133343cc00c00f003c43f2
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 1086751437
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c0f8cf3f3340f133343f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 1086751457
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30fcb03e03c40300ff0ccd
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 1086751537
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcf0fe0fcb03ecff83f133343fc00c03f003c4fcd
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 1086751557
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3c0fb0fecff8ccd3f340f100c03fc0fc43f2
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 1086751577
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcf03ec3fb3fe3334fcd00c03fc03c43f2
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 1086751597
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccff3cffb03ec3f8cf33f343f133343fc00c03f003c43f2
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 1150751217
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f30ff80fec3fb3fe0fc83cd3f343f100c00f1333703e
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 1214751217
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff30ffb3fe33cc3f2c0f8ccd00c00f13f370fe
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 8958751217
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3f3feccfb0fe33ccfcd0fc80f100c0330333703e
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 21758751217
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30fff3fec0fb0fe33ccccd3f340f100c03f00fc43f2
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 1281959217
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f3f23fcbff23337ccd00c00f1c3c43f2
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 2625959217
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffcb003cfcb0f20fc8ff2f334c0d33340f100c0031c3c40f2
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
