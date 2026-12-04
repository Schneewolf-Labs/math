import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c1627M : Machine 4 := unpackMachine4 11291845387
noncomputable def c1627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff20038f3200c8c3233c8fcc00c40cc00000c03330331
noncomputable def c1627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3c30fffcfc0ffc3cf33fccfc333c38c330ccfcf3
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1627t⟩
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tl.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tr.values = true := by
  decide +kernel
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 11295045387
noncomputable def c1628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff23038f3200c8c3233c8fcc00c40cc00000c03330331
noncomputable def c1628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3c30f003fc0ffc3ff33f3cc33330cfc333ccfff3
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1628t⟩
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tl.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tr.values = true := by
  decide +kernel
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 11304645387
noncomputable def c1629tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0310333000313c0c4f0cc000000cc00c333f0cc
noncomputable def c1629tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f2030c830f23c3c830320ccc4f331fccc7f032
noncomputable def c1629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1629tll c1629tlr
noncomputable def c1629trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc3e030f83c3e3f0f8f03e3f3cbfcf20c0fbf03e
noncomputable def c1629trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30f00c3c330f3cc3cf00ffc0cc03330cccff00f
noncomputable def c1629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1629trl c1629trr
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1629t⟩
theorem c1629tll_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629tll.values = true := by
  decide +kernel
theorem c1629tlr_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629tlr.values = true := by
  decide +kernel
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1629tll c1629tlr (by decide +kernel) c1629tll_closed c1629tlr_closed
theorem c1629trl_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629trl.values = true := by
  decide +kernel
theorem c1629trr_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629trr.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1629trl c1629trr (by decide +kernel) c1629trl_closed c1629trr_closed
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 11307845387
noncomputable def c1630tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313f33fcc00c4ccc00000c00333ccc
noncomputable def c1630tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf23fcbf3230cbc323cc8cf2
noncomputable def c1630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1630tll c1630tlr
noncomputable def c1630trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccfc330ccff3e30fbc3e3cf8c33
noncomputable def c1630trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30ff3cfff3f03cf0f
noncomputable def c1630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1630trl c1630trr
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1630t⟩
theorem c1630tll_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tll.values = true := by
  decide +kernel
theorem c1630tlr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tlr.values = true := by
  decide +kernel
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1630tll c1630tlr (by decide +kernel) c1630tll_closed c1630tlr_closed
theorem c1630trl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630trl.values = true := by
  decide +kernel
theorem c1630trr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630trr.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1630trl c1630trr (by decide +kernel) c1630trl_closed c1630trr_closed
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 11311045387
noncomputable def c1631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff230f8f3200c8c3233c8fcc00c40cc00000c03330331
noncomputable def c1631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03c30ffc3ff33f3cc33330cfc333ccfff3
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1631t⟩
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tl.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tr.values = true := by
  decide +kernel
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 11317445387
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff230f8f3200c8c3233c8fcc00c40cc00000c03330331
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03c30ffc3ff33f3cc33330cfc333ccfff3
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 11323845387
noncomputable def c1633tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80310cc4ccc00000c00330fcc
noncomputable def c1633tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf803e30f83f23cc80f233c8ff2
noncomputable def c1633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1633tll c1633tlr
noncomputable def c1633trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cc33303f8c33f0ccf33
noncomputable def c1633trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c1633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c1633trl c1633trr
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1633t⟩
theorem c1633tll_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tll.values = true := by
  decide +kernel
theorem c1633tlr_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tlr.values = true := by
  decide +kernel
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1633tll c1633tlr (by decide +kernel) c1633tll_closed c1633tlr_closed
theorem c1633trl_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633trl.values = true := by
  decide +kernel
theorem c1633trr_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633trr.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c1633trl c1633trr (by decide +kernel) c1633trl_closed c1633trr_closed
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 11327045387
noncomputable def c1634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e33c8ff20cc803230c8f3200c43cc3f300cc00000c03330331
noncomputable def c1634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf033fccf0c3fff3f03ff0ff3cff3333cc33330cfc333cccff3
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1634t⟩
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tl.values = true := by
  decide +kernel
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tr.values = true := by
  decide +kernel
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 12546245387
noncomputable def c1635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff200ccc323cc8cf23f3003100000c03330331
noncomputable def c1635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c30f3c3ff0f003cc0ffccfcf3ffcfc0f
noncomputable def c1635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1635tl c1635tr
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1635t⟩
theorem c1635tl_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635tl.values = true := by
  decide +kernel
theorem c1635tr_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635tr.values = true := by
  decide +kernel
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1635tl c1635tr (by decide +kernel) c1635tl_closed c1635tr_closed
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 16389445387
noncomputable def c1636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc0e30cbc32f0cccf130c7c31f330000c000ccc00c7cf1
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1636t⟩
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  decide +kernel
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 16392645387
noncomputable def c1637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cffc0ef0cf33ff3c703133c7ccc0000ccc00c4c32
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1637t⟩
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  decide +kernel
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 16395845387
noncomputable def c1638tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3303ccccf330fccccc330f0cc00003c0cc0c333f0cc
noncomputable def c1638tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf10f3c73cf13f3c4f0f13c0c430f1cc3c7f0f1
noncomputable def c1638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1638tll c1638tlr
noncomputable def c1638trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0ccf30efcc3b3033f33c8f00e0c0cbf032f03cbf00e
noncomputable def c1638trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f0ccff333f3ccfc033f3cccff333cc0ffc33f
noncomputable def c1638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1638trl c1638trr
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1638t⟩
theorem c1638tll_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tll.values = true := by
  decide +kernel
theorem c1638tlr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tlr.values = true := by
  decide +kernel
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1638tll c1638tlr (by decide +kernel) c1638tll_closed c1638tlr_closed
theorem c1638trl_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trl.values = true := by
  decide +kernel
theorem c1638trr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trr.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1638trl c1638trr (by decide +kernel) c1638trl_closed c1638trr_closed
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 16405445387
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c4c31f0c4cf13333ccc0000c0cf030031
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ff0cbc0ef0ccc3f
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 16411845387
noncomputable def c1640tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccc7fc3100cc400313cf33f3ccfc0c4fcccfc3303ccc0c33000000330000cc3c333fccc
noncomputable def c1640tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c830f2fc3cbfc32fc0c83c32fccc800323cfc7f3f13f3c4f0f1fc3c43cf1ff3c43032
noncomputable def c1640tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1640tll c1640tlr
noncomputable def c1640trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0cff0330f0cc3033fc33bfcce3c0ccf30e3f03bfc0efc038000e0c038f00e0f03bf30e
noncomputable def c1640trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcfc3f3f3fcfcf33f00cfc333ffccfcfc3f3c0fff03ffc3cc03333cccff333ff3cffc3f
noncomputable def c1640tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261171) c1640trl c1640trr
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0xfcf0c0), c1640t⟩
theorem c1640tll_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640tll.values = true := by
  decide +kernel
theorem c1640tlr_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640tlr.values = true := by
  decide +kernel
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1640tll c1640tlr (by decide +kernel) c1640tll_closed c1640tlr_closed
theorem c1640trl_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640trl.values = true := by
  decide +kernel
theorem c1640trr_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640trr.values = true := by
  decide +kernel
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261171) c1640trl c1640trr (by decide +kernel) c1640trl_closed c1640trr_closed
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 16415045387
noncomputable def c1641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ff03bc33f0fcc3233c7cf100c40003333cccf0c7c32
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1641t⟩
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  decide +kernel
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 16424645387
noncomputable def c1642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0cfc32f0f833ff3c7c3133c7ccc0000ccc00c4c32
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1642t⟩
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  decide +kernel
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 16427845387
noncomputable def c1643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc33f0cbc3e0cfccf1f3c7ccc0000ccc00c4c32
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1643t⟩
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  decide +kernel
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 16431045387
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff0fbc330cfccf1f3c7ccc0000ccc00c4c32
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 16437445387
noncomputable def c1645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffc3ef0cccf10000ccc00c4c32
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1645t⟩
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  decide +kernel
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 17666245387
noncomputable def c1646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3ff3cbc330cfcc32f0cbccc0000ccc00c4cf2
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1646t⟩
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  decide +kernel
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 18946245387
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc8c3200c43313cc83cc3f30ccc00000c0f333fcc
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0cfcf3ffcfcff3ffcccf30ccff33f3cfc3f
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 21506245387
noncomputable def c1648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20cc4c323cc8fcc00000c03330031
noncomputable def c1648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3ffff3f0cff33f3cfc3f
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1648t⟩
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tl.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tr.values = true := by
  decide +kernel
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 22792645387
noncomputable def c1649tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf13f3c7c0f1033c43cf1000c4c0310000030cccc330c0f1
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cfcf03300cfcc33f0cc38f30e0c0cb3032cc03bf30e
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1649t⟩
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tl.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 22815045387
noncomputable def c1650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fffcc03ffcccf0ef0cfcf33cc80f130c8fcc0000ccc00c4c0e
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1650t⟩
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  decide +kernel
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 22831045387
noncomputable def c1651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc33ffcccf3ef0cfcf33cc80f130c8fcc0000ccc00c4c3e
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1651t⟩
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  decide +kernel
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 22847045387
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0fc4c323cc80310000ccc3f300f1
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffcc33f03fff3333f8ffef0cfcf3
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 24069445387
noncomputable def c1653tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccccc300ccc33300c00000c0003030c
noncomputable def c1653tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc80f233c8c323f300310cc4f32
noncomputable def c1653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1653tll c1653tlr
noncomputable def c1653trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3333cccc333338fce00cfc33
noncomputable def c1653trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33fffccc3ff0fcf3f
noncomputable def c1653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1653trl c1653trr
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1653t⟩
theorem c1653tll_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tll.values = true := by
  decide +kernel
theorem c1653tlr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tlr.values = true := by
  decide +kernel
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1653tll c1653tlr (by decide +kernel) c1653tll_closed c1653tlr_closed
theorem c1653trl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653trl.values = true := by
  decide +kernel
theorem c1653trr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653trr.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1653trl c1653trr (by decide +kernel) c1653trl_closed c1653trr_closed
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 24075845387
noncomputable def c1654tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbcaf24c334bf10000000002281000124c334bf104af24c334bf10025c02619a4800000000001009725c0000981c000050000982c95e5c02619a48
noncomputable def c1654tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x25c000096c20025c0001b93695e5c0001b936002570261b92e000000260f382000050000058a000000261f91e95e570261b92e
noncomputable def c1654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2659014252954498) c1654tll c1654tlr
noncomputable def c1654trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xe4b8700000483bcaf200130e6e0001200130e7ebcb9200000e6e00257026195d295e57026195d204b9200000e6e04af200130e6e
noncomputable def c1654trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xbcb9200130cf3bcaeb00130de704b9200130cf30000700130fbf000000013079704b8d00000da7bcb8d00000da704aeb00130de7
noncomputable def c1654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 734439408771) c1654trl c1654trr
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2637024020436674) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0x2619001300000900000), (unpackWindows 12 4 5 0x9725c95e5c0025c95e5700257bcb9204b92bcaf204af2000120000500000), c1654t⟩
theorem c1654tll_closed : every (GhostNGram.checkLocal c1654M c1654S 3) c1654tll.values = true := by
  decide +kernel
theorem c1654tlr_closed : every (GhostNGram.checkLocal c1654M c1654S 3) c1654tlr.values = true := by
  decide +kernel
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 3) c1654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2659014252954498) c1654tll c1654tlr (by decide +kernel) c1654tll_closed c1654tlr_closed
theorem c1654trl_closed : every (GhostNGram.checkLocal c1654M c1654S 3) c1654trl.values = true := by
  decide +kernel
theorem c1654trr_closed : every (GhostNGram.checkLocal c1654M c1654S 3) c1654trr.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 3) c1654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 734439408771) c1654trl c1654trr (by decide +kernel) c1654trl_closed c1654trr_closed
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 3) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2637024020436674) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 24079045387
noncomputable def c1655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cffff3fccfcf300fc0ce3cc80f200c40003330fcc30cbc33
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1655t⟩
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  decide +kernel
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 24085445387
noncomputable def c1656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cffcf3f0cff33ffcc0f230c8f323f300000c00ccc00c40ce
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1656t⟩
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  decide +kernel
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 24091845387
noncomputable def c1657tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4fcc00c4ccc00000c003303cc
noncomputable def c1657tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338ff20c380f230c83323cc8cf2
noncomputable def c1657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1657tll c1657tlr
noncomputable def c1657trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cc3333f38c33f0ccf33
noncomputable def c1657trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33fffccc3ff0fcf3f
noncomputable def c1657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1657trl c1657trr
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1657t⟩
theorem c1657tll_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tll.values = true := by
  decide +kernel
theorem c1657tlr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tlr.values = true := by
  decide +kernel
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1657tll c1657tlr (by decide +kernel) c1657tll_closed c1657tlr_closed
theorem c1657trl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657trl.values = true := by
  decide +kernel
theorem c1657trr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657trr.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1657trl c1657trr (by decide +kernel) c1657trl_closed c1657trr_closed
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 24095045387
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce3338cf23cc80f23fc80310cc4ccc00000c03f30c32
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0cfcf3ffcffff330fff33f0cc333f3cfc3f
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 24101445387
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c4c323cc8ccc0000c0c3c30fcc
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cffff3f0cff33f3cc03f
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 24107845387
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3ef0fbcf2fcc80f2ffcbc3200c4c323f300003333cccff30f32
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33f30ffc3f3cffcf3f0cff333ff80fe33fbcfefffbff3
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 24111045387
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f30fc33ff3cfc33fccfff303c8c323cc8fcc0000ccc00c40fe
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 24117445387
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc80fe03c8c323cc8cf200c43cc3f303c000000c03330331
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3ff0fc33ffcffcf3ffcc3333ffbc33fcccc3f
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 24123845387
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe3cc80f20fc80310000ccc3f30c32
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0cfcf3f33ffff3f0cff33f3ccc3f
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 24127045387
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fe03f8cfe0fc80f233c8ff230c80310cc4ccc00003c03f30f32
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcf3ffcffcfff0ffff330ffcf3f0cff330fcc33f
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 25346245387
noncomputable def c1665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cff333cc8cf23fc80310cc4ccc00003c03f30c32
noncomputable def c1665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0fc33ff3cc3f3ffcff3f
noncomputable def c1665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1665tl c1665tr
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1665t⟩
theorem c1665tl_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tl.values = true := by
  decide +kernel
theorem c1665tr_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tr.values = true := by
  decide +kernel
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1665tl c1665tr (by decide +kernel) c1665tl_closed c1665tr_closed
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 3586277427
noncomputable def c1666tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f0cfccf00fc0ff00cc0f3000c00003c00c3003c0
noncomputable def c1666tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0c3400dc034c0dccc4f3100c70310cc7f31
noncomputable def c1666tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1666tll c1666tlr
noncomputable def c1666trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc803333cbcf23fc83cdcf340cd3c37f0dc334c32
noncomputable def c1666trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfff3fc0f033fccf0fcf3f3f0cc0f3c3cc00f
noncomputable def c1666tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1666trl c1666trr
noncomputable def c1666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1666tl c1666tr
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1666t⟩
theorem c1666tll_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tll.values = true := by
  decide +kernel
theorem c1666tlr_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tlr.values = true := by
  decide +kernel
theorem c1666tl_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1666tll c1666tlr (by decide +kernel) c1666tll_closed c1666tlr_closed
theorem c1666trl_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666trl.values = true := by
  decide +kernel
theorem c1666trr_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666trr.values = true := by
  decide +kernel
theorem c1666tr_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1666trl c1666trr (by decide +kernel) c1666trl_closed c1666trr_closed
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1666tl c1666tr (by decide +kernel) c1666tl_closed c1666tr_closed
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 16386277427
noncomputable def c1667tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f0fc0ff03c3cf3003c00003c0033033c0
noncomputable def c1667tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30dcc37f313037c0d0cc7331c0c4c31f0c4f31
noncomputable def c1667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1667tll c1667tlr
noncomputable def c1667trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbc3233cbcf23f37fcdfc34ccdf334c32
noncomputable def c1667trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffffffc3fc3ffcff0fcf3f3f0cc0f3c3cf03f
noncomputable def c1667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1667trl c1667trr
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1667t⟩
theorem c1667tll_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tll.values = true := by
  decide +kernel
theorem c1667tlr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tlr.values = true := by
  decide +kernel
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1667tll c1667tlr (by decide +kernel) c1667tll_closed c1667tlr_closed
theorem c1667trl_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667trl.values = true := by
  decide +kernel
theorem c1667trr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667trr.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1667trl c1667trr (by decide +kernel) c1667trl_closed c1667trr_closed
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 3586317427
noncomputable def c1668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc03cc0ff0cfc0d30c800fc0c7cfc00c7c3c0003c0033f0c0d
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1668t⟩
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  decide +kernel
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 4866317427
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cfcf3f0031f0f00fc0003c0030f30fc
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0f30c8c33f034032c0cbc33
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 16386317427
noncomputable def c1670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30ffc32f034c32f0cfc3100c4c3133f0000f003c3cf3f0c0d
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1670t⟩
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  decide +kernel
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 17666317427
noncomputable def c1671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0ccc32f0c803f3037cfc00c7c3c0003c0033f3c0d
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1671t⟩
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  decide +kernel
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 1026373427
noncomputable def c1672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3300c4c3df0f40fc33f0c3c0003c00f0f3cfc
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1672t⟩
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  decide +kernel
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 1029581427
noncomputable def c1673tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfccff3c3cc3f0cfcf00303c00030003000c3c
noncomputable def c1673tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf130c7c31fff0031c0c40f1
noncomputable def c1673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1673tll c1673tlr
noncomputable def c1673trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1673trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcce3f3bfce303bc0efff4c32f0c8cce
noncomputable def c1673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1673trl c1673trr
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1673t⟩
theorem c1673tll_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tll.values = true := by
  decide +kernel
theorem c1673tlr_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tlr.values = true := by
  decide +kernel
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1673tll c1673tlr (by decide +kernel) c1673tll_closed c1673tlr_closed
theorem c1673trl_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673trl.values = true := by
  decide +kernel
theorem c1673trr_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673trr.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1673trl c1673trr (by decide +kernel) c1673trl_closed c1673trr_closed
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 1032781427
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3dffc703dcfc7cf10fc4ff1c0c7cfc00c7c3c0003c0033f0cf1
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333f3bfce3338c32f03bcce3ff43fdcff4cfd03f70fdf3f7ffd
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 1035981427
noncomputable def c1675tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c3f0cfcf3f3c3c0003c0030f00fc
noncomputable def c1675tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f40fdc3f7ff10fc73f13fc4c3d
noncomputable def c1675tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1675tll c1675tlr
noncomputable def c1675trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce30c800ec03bffd0ff73fd3ff4032
noncomputable def c1675trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffce30cf3ce333bcce0f38fce
noncomputable def c1675tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1675trl c1675trr
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1675t⟩
theorem c1675tll_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tll.values = true := by
  decide +kernel
theorem c1675tlr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tlr.values = true := by
  decide +kernel
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1675tll c1675tlr (by decide +kernel) c1675tll_closed c1675tlr_closed
theorem c1675trl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675trl.values = true := by
  decide +kernel
theorem c1675trr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675trr.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1675trl c1675trr (by decide +kernel) c1675trl_closed c1675trr_closed
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 1064781427
noncomputable def c1676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d00c43f130f4cfc0003c00f0f3cfc
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330c8cfe3ff8ffd33f7cfd0ff7ffd
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1676t⟩
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tl.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 1067981427
noncomputable def c1677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f43f130f7c3d33f3cfc0003c00f0f0031
noncomputable def c1677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cccfef3f8ffe30cbc320ff4ffdfff7c3e
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1677t⟩
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tl.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tr.values = true := by
  decide +kernel
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 1035989427
noncomputable def c1678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303130f4cfcf3f0031f0f00fc0003c0030f30fc
noncomputable def c1678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccccef338c33c0380ce00c8c32003b0ce
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1678t⟩
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678tl.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678tr.values = true := by
  decide +kernel
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 1051989427
noncomputable def c1679tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0f0f3cfcf3cc00003c00fc00c3c
noncomputable def c1679tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d30f7c3d3cf7ffcf3f03fc3ff0031
noncomputable def c1679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1679tll c1679tlr
noncomputable def c1679trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef03830e3c3800e30c83323cc8c0e
noncomputable def c1679trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cfc33333bcce30ccf33
noncomputable def c1679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1679trl c1679trr
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1679t⟩
theorem c1679tll_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tll.values = true := by
  decide +kernel
theorem c1679tlr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tlr.values = true := by
  decide +kernel
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1679tll c1679tlr (by decide +kernel) c1679tll_closed c1679tlr_closed
theorem c1679trl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679trl.values = true := by
  decide +kernel
theorem c1679trr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679trr.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1679trl c1679trr (by decide +kernel) c1679trl_closed c1679trr_closed
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 1061589427
noncomputable def c1680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3303fbc3d30c8cfe00c4cfcf3f0c3c0003c00f0f0c3d
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1680t⟩
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  decide +kernel
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 1064789427
noncomputable def c1681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cc0fef0f4c3233fbcfc00c7c3c0003c0033f0c3d
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1681t⟩
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  decide +kernel
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 1067989427
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbc3ef0c8c3e03fbc3d00c4c3d33f0000f003c3cf3f0c32
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 1077589427
noncomputable def c1683t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0ccf03d0c0c830fe0c3f003fc00003f0003c0f00031
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1683t⟩
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683t.values = true := by
  decide +kernel
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 3586397427
noncomputable def c1684t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc30cf3c0f430323c0cc03fc000c4f03c00003f0000c3f0c03d
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1684t⟩
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684t.values = true := by
  decide +kernel
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 16386397427
noncomputable def c1685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc33f0f4c3203ffcfc00c7c3c0003c0033f0c3d
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1685t⟩
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  decide +kernel
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 2306277447
noncomputable def c1686tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f30fcff0003cc0f03c0cf00cc00003000f300fc0
noncomputable def c1686tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc4c0d0cc73313cc703130c73fcf3f03fc00c7c31
noncomputable def c1686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1686tll c1686tlr
noncomputable def c1686trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2f0c8cf2f3c8ccd3f34f0d0c3730dfc34c32
noncomputable def c1686trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cfff3fc0fc33fccf0fcf3f3f0cc0f3c3cf00f
noncomputable def c1686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1686trl c1686trr
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1686t⟩
theorem c1686tll_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tll.values = true := by
  decide +kernel
theorem c1686tlr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tlr.values = true := by
  decide +kernel
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1686tll c1686tlr (by decide +kernel) c1686tll_closed c1686tlr_closed
theorem c1686trl_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686trl.values = true := by
  decide +kernel
theorem c1686trr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686trr.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1686trl c1686trr (by decide +kernel) c1686trl_closed c1686trr_closed
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 3586277447
noncomputable def c1687tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f33c03f03fc03303cc000000c0c3003c0
noncomputable def c1687tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330d3c3700df03430d3cc7f31c0c4331ccc400d
noncomputable def c1687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1687tll c1687tlr
noncomputable def c1687trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cfcf23fcbff2cf34c3203370cd0f34cf2
noncomputable def c1687trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c0cff33c3cfcfcc00f03cf0f30fcfc0f
noncomputable def c1687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1687trl c1687trr
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1687t⟩
theorem c1687tll_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tll.values = true := by
  decide +kernel
theorem c1687tlr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tlr.values = true := by
  decide +kernel
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1687tll c1687tlr (by decide +kernel) c1687tll_closed c1687tlr_closed
theorem c1687trl_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687trl.values = true := by
  decide +kernel
theorem c1687trr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687trr.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1687trl c1687trr (by decide +kernel) c1687trl_closed c1687trr_closed
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 15106277447
noncomputable def c1688tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3cf0f0fc00f033c0ff030c03303c000000c000303cc0
noncomputable def c1688tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3700dccc4f31fcc7031f0c7ffcf3f0ffc00c4331
noncomputable def c1688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1688tll c1688tlr
noncomputable def c1688trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc8cf230cbc32f3cbf0df33730df03430d3c37fcd
noncomputable def c1688trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfffffff0ff0fff3fc3f3cfcc0f3c0cfc33c3cf03f
noncomputable def c1688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1688trl c1688trr
noncomputable def c1688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1688tl c1688tr
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1688t⟩
theorem c1688tll_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688tll.values = true := by
  decide +kernel
theorem c1688tlr_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688tlr.values = true := by
  decide +kernel
theorem c1688tl_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1688tll c1688tlr (by decide +kernel) c1688tll_closed c1688tlr_closed
theorem c1688trl_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688trl.values = true := by
  decide +kernel
theorem c1688trr_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688trr.values = true := by
  decide +kernel
theorem c1688tr_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1688trl c1688trr (by decide +kernel) c1688trl_closed c1688trr_closed
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1688tl c1688tr (by decide +kernel) c1688tl_closed c1688tr_closed
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 16386277447
noncomputable def c1689tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7fc033f3cfc0f033c00000cc0f300fc0
noncomputable def c1689tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c37c0d0c3730d3cc7f31f0c4331ccc4c0d
noncomputable def c1689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1689tll c1689tlr
noncomputable def c1689trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2c0cccf2f3c8ff2ff34c323337ccd3f37c32
noncomputable def c1689trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffff0fff3ff3ffcfcf03f03cf0f30fcfc3f
noncomputable def c1689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1689trl c1689trr
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1689t⟩
theorem c1689tll_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tll.values = true := by
  decide +kernel
theorem c1689tlr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tlr.values = true := by
  decide +kernel
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1689tll c1689tlr (by decide +kernel) c1689tll_closed c1689tlr_closed
theorem c1689trl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689trl.values = true := by
  decide +kernel
theorem c1689trr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689trr.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1689trl c1689trr (by decide +kernel) c1689trl_closed c1689trr_closed
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 8706317447
noncomputable def c1690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0ccc0f30cbc31f037c3200c4cfcf3f0c3c000003cf0f0c31
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1690t⟩
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  decide +kernel
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 15106317447
noncomputable def c1691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdf3f00310cc40c00000c00f000cfc
noncomputable def c1691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc033f034c3233cbc33
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1691t⟩
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tl.values = true := by
  decide +kernel
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tr.values = true := by
  decide +kernel
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 1029581447
noncomputable def c1692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3dffc4c3dcfc4c310fc4ff100c7cfccff30fc000303c33f3031
noncomputable def c1692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc33f33bc323338fcefff73fd3ff7cfdc3f4cfd0ff4c32
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1692t⟩
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tl.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tr.values = true := by
  decide +kernel
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 1032781447
noncomputable def c1693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303df0f4ff10fc73f1ffc703133c7cfc0000cfc00c7cf1
noncomputable def c1693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef0cfccef038cce3f38ffdfff43fd33f7cfdcff4c32
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1693t⟩
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tl.values = true := by
  decide +kernel
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tr.values = true := by
  decide +kernel
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 1035981447
noncomputable def c1694tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4031c0c4cfc00000fcc3f3cfc
noncomputable def c1694tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f7c3d3fc7ff130f40fd
noncomputable def c1694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1694tll c1694tlr
noncomputable def c1694trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33800ec038032cff4ffdfff4c32
noncomputable def c1694trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffce30cf3ce333bcce0f38fce
noncomputable def c1694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1694trl c1694trr
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1694t⟩
theorem c1694tll_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tll.values = true := by
  decide +kernel
theorem c1694tlr_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tlr.values = true := by
  decide +kernel
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1694tll c1694tlr (by decide +kernel) c1694tll_closed c1694tlr_closed
theorem c1694trl_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694trl.values = true := by
  decide +kernel
theorem c1694trr_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694trr.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1694trl c1694trr (by decide +kernel) c1694trl_closed c1694trr_closed
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 1045581447
noncomputable def c1695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c4031f0c7cf133f0f3cfcf3c3c0000c3c0cf3cfc
noncomputable def c1695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc33f33bc0e3338fce30c8ffdfff7cfdf0f4cfd0ff7c32
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1695t⟩
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tl.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tr.values = true := by
  decide +kernel
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 1061581447
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d00c7c310fc7cfc0003c3c33f3ffc
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0c8cfe3ffbffdf3f43fd3ff4c32
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 1064781447
noncomputable def c1697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3330c8ffdfff4cfef3f7c3d33f40310000cfc0fc43fd
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1697t⟩
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  decide +kernel
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 1067981447
noncomputable def c1698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40310000cfcf3f03f1
noncomputable def c1698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f8ffefffbc3efff4c32f0c8cfe
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1698t⟩
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tl.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tr.values = true := by
  decide +kernel
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 1045589447
noncomputable def c1699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31fcf0cfcf3f033c0000c3cf0f0f3c
noncomputable def c1699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f038ccef338c3233c7cf1f0f7c32
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1699t⟩
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tl.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tr.values = true := by
  decide +kernel
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 3586397447
noncomputable def c1700tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03df00f43ffc000c40f3100ff033fc000000fc00c3f00ffc
noncomputable def c1700tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fd03ff4c3fdf0ff433fd0c3f4f0fd003f4c0fdf03f403fd
noncomputable def c1700tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1700tll c1700tlr
noncomputable def c1700trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30cfccf0330c3ccf0f30c0c833f2f3ff43ffd3fff43ff2
noncomputable def c1700trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcf3ff3c33cf3cf3c0fcf0c33cf0cf03fcc3ff33ffcc03cf
noncomputable def c1700tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c1700trl c1700trr
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1700t⟩
theorem c1700tll_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tll.values = true := by
  decide +kernel
theorem c1700tlr_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tlr.values = true := by
  decide +kernel
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1700tll c1700tlr (by decide +kernel) c1700tll_closed c1700tlr_closed
theorem c1700trl_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700trl.values = true := by
  decide +kernel
theorem c1700trr_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700trr.values = true := by
  decide +kernel
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c1700trl c1700trr (by decide +kernel) c1700trl_closed c1700trr_closed
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 1039061467
noncomputable def c1701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4cfc0000cc0f303cfc
noncomputable def c1701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0ec0ccc32cc34f0dfc34c0e
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1701t⟩
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tl.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tr.values = true := by
  decide +kernel
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 1039101467
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c8f00e0fc340c0d0cc3430320f3f0ffc00c3f0fcc000000f0c03cf000031
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fcfcff3f03cfcf333fccfccf3f0ccfcc333f0cfc0333cc38ff0e3c0ccf333
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 1039133467
noncomputable def c1703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033f0ccc323cf7f3df03bcfc00c7cc00000cc033f033d
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1703t⟩
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  decide +kernel
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 1039141467
noncomputable def c1704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f03b033fcf433d3cf4c3233c7cfc00c7cc00000cc033f3cf1
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1704t⟩
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  decide +kernel
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 8735045467
noncomputable def c1705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0ef0cc031000003c33f0c32
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1705t⟩
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  decide +kernel
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 11295045467
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20cc403230c8cfc00000c003f0031
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc33303bc0e00cfc33
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 12575045467
noncomputable def c1707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc33f038033003c33130c8cfc00000c000c4cf2
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1707t⟩
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  decide +kernel
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 21535045467
noncomputable def c1708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0ccc0ef03803f30c80310cc40fc00000c033f0cf2
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1708t⟩
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  decide +kernel
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 24095045467
noncomputable def c1709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03bf0e3cc80f233c80310cc4cfc00000c03ff0c32
noncomputable def c1709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0ccff33333bccef0cfcf3
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1709t⟩
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tl.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tr.values = true := by
  decide +kernel
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 25375045467
noncomputable def c1710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e30c8cf23fc803100003c033f0331
noncomputable def c1710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1710t⟩
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tl.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tr.values = true := by
  decide +kernel
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 1061573467
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f0f4c3230fbcfc00c40fc0003c0033f0c3d
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 1061581467
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd0fc4c3df0f7cfcfff3c3c0003c0033f0031
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cccfef3f8ffe30cbc320ff4ffdfff7c3e
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 1061589467
noncomputable def c1713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbc3e30cbc3203f8c3df3f0031f0f0000f000c3c33f3c3d
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1713t⟩
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  decide +kernel
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 1080701467
noncomputable def c1714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccd3f340310000cfc3ff030d
noncomputable def c1714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfffef0fbf3ef3fbc33
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1714t⟩
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tl.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tr.values = true := by
  decide +kernel
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 12603845467
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff8cfef3fbc3e0fc8ff2fcf8f320cc4c323ff00000300cfc00c4cf2
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0f0c3cf0f333cc0fffcc00ffccfffe00cfc33f3cfc0f
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 15163845467
noncomputable def c1716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f200c4c32f0cbcfc0003c3c33f3ffc
noncomputable def c1716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fcffe33fbcfe0ffbffe
noncomputable def c1716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1716tl c1716tr
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1716t⟩
theorem c1716tl_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tl.values = true := by
  decide +kernel
theorem c1716tr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tr.values = true := by
  decide +kernel
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1716tl c1716tr (by decide +kernel) c1716tl_closed c1716tr_closed
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 25403845467
noncomputable def c1717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf20fc8ff200c433100003c033f0c32
noncomputable def c1717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0ffbc330fcccff
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1717t⟩
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tl.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tr.values = true := by
  decide +kernel
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 4927045467
noncomputable def c1718tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30320cfc83ffc000c40f3100ff033fc000000fc00c3f00ffc
noncomputable def c1718tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fef0ff830fe3c3f803fe003f8c0fe300fbc03e3c0fbc0fe
noncomputable def c1718tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1718tll c1718tlr
noncomputable def c1718trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30cfccf0330c3ccf0f3f3ff83ffe3cff80ffe33ff8fffe
noncomputable def c1718trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcf3ff3c33cf3cf3c0fcf0c33cf0cf03fcc3ff33ffcc03cf
noncomputable def c1718tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c1718trl c1718trr
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1718t⟩
theorem c1718tll_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tll.values = true := by
  decide +kernel
theorem c1718tlr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tlr.values = true := by
  decide +kernel
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1718tll c1718tlr (by decide +kernel) c1718tll_closed c1718tlr_closed
theorem c1718trl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trl.values = true := by
  decide +kernel
theorem c1718trr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trr.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c1718trl c1718trr (by decide +kernel) c1718trl_closed c1718trr_closed
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 8767045467
noncomputable def c1719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31fcf0cfcf3f033c0000c3cf0f0f3c
noncomputable def c1719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fc3ef0c8cf2f3cbc33
noncomputable def c1719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1719tl c1719tr
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1719t⟩
theorem c1719tl_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tl.values = true := by
  decide +kernel
theorem c1719tr_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tr.values = true := by
  decide +kernel
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1719tl c1719tr (by decide +kernel) c1719tl_closed c1719tr_closed
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 11327045467
noncomputable def c1720tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200c433130c83fc00003c033f0ffc
noncomputable def c1720tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f3efcfbc3e33c8ff230f833e
noncomputable def c1720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1720tll c1720tlr
noncomputable def c1720trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf3f3cff333ffbffef0cc0f3
noncomputable def c1720trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccff03ff0f033fccf
noncomputable def c1720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1720trl c1720trr
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1720t⟩
theorem c1720tll_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tll.values = true := by
  decide +kernel
theorem c1720tlr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tlr.values = true := by
  decide +kernel
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1720tll c1720tlr (by decide +kernel) c1720tll_closed c1720tlr_closed
theorem c1720trl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720trl.values = true := by
  decide +kernel
theorem c1720trr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720trr.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1720trl c1720trr (by decide +kernel) c1720trl_closed c1720trr_closed
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 12607045467
noncomputable def c1721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbffef0f8cf23fcbf3e30c80310cc4cfc00000c03ff0f32
noncomputable def c1721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cf0ffc3fccff03c00f303fcf3f0cff33ffcc30f
noncomputable def c1721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1721tl c1721tr
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1721t⟩
theorem c1721tl_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tl.values = true := by
  decide +kernel
theorem c1721tr_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tr.values = true := by
  decide +kernel
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1721tl c1721tr (by decide +kernel) c1721tl_closed c1721tr_closed
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 21567045467
noncomputable def c1722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2f0f833130c8cf20ff0ffc00003c033f0031
noncomputable def c1722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cfc3ff3f8ffefff8cff
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1722t⟩
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tl.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tr.values = true := by
  decide +kernel
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 24127045467
noncomputable def c1723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf20fc8ff200c433100003c033f0c32
noncomputable def c1723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f0ff8ffef0cccff
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1723t⟩
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tl.values = true := by
  decide +kernel
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tr.values = true := by
  decide +kernel
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 25407045467
noncomputable def c1724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c3233c803100003c033f0331
noncomputable def c1724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1724t⟩
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tl.values = true := by
  decide +kernel
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tr.values = true := by
  decide +kernel
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 11285445487
noncomputable def c1725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f3038c33f0cc03130c80fc000003c33f000e
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1725t⟩
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  decide +kernel
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 11295045487
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c833100c8cfc00000c003f0031
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc330038c0e00cfc33
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 11317445487
noncomputable def c1727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc3e33c803ef0cc0310cc40fc00000c033f0c32
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1727t⟩
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  decide +kernel
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 11327045487
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f833e33c83323cc8ff20cc4ffc00c4cfc00003c00ff0c32
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333ff0f033fccfffcfcf33fcc0f3f0cff3333cfc0f
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 12546245487
noncomputable def c1729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f00cfc33003c33130c8cfc00000c000c4cf2
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1729t⟩
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  decide +kernel
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 24085445487
noncomputable def c1730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38fce30c8f3233383fc3ff033c000030033f0031
noncomputable def c1730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff3fcfff3fccccf3f3cfc3f
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1730t⟩
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tl.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tr.values = true := by
  decide +kernel
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 24095045487
noncomputable def c1731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce3338cf23cc80f23fc80310cc4cfc00000c03ff0c32
noncomputable def c1731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0cfcf3ffcffff330fff33f0cc333f3cfc3f
noncomputable def c1731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1731tl c1731tr
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1731t⟩
theorem c1731tl_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tl.values = true := by
  decide +kernel
theorem c1731tr_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tr.values = true := by
  decide +kernel
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1731tl c1731tr (by decide +kernel) c1731tl_closed c1731tr_closed
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 24117445487
noncomputable def c1732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20cc4c3233c83fc00003c033f0031
noncomputable def c1732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1732t⟩
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tl.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tr.values = true := by
  decide +kernel
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 24127045487
noncomputable def c1733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cf20fc8ff200c433100003c033f0c32
noncomputable def c1733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbc330fcccff
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1733t⟩
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tl.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tr.values = true := by
  decide +kernel
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 25346245487
noncomputable def c1734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fcff230c8cf200c40000f00cfc0cc7c33
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1734t⟩
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  decide +kernel
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 3586253527
noncomputable def c1735tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3f03fc000f03c000000c0c3033c0
noncomputable def c1735tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4031c0c4ffcf3f03fccff3ffc
noncomputable def c1735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1735tll c1735tlr
noncomputable def c1735trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3c37f0dc33430d3cc7f31c03730d
noncomputable def c1735trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33fff233cbcf23fcbc33
noncomputable def c1735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1735trl c1735trr
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1735t⟩
theorem c1735tll_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tll.values = true := by
  decide +kernel
theorem c1735tlr_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tlr.values = true := by
  decide +kernel
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1735tll c1735tlr (by decide +kernel) c1735tll_closed c1735tlr_closed
theorem c1735trl_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735trl.values = true := by
  decide +kernel
theorem c1735trr_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735trr.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1735trl c1735trr (by decide +kernel) c1735trl_closed c1735trr_closed
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 3586261527
noncomputable def c1736tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5e222815b9800030956e626f196073300000a040000002281733004de2519828009b9c0000000040000026f1100000004de2500028009bac
noncomputable def c1736tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x558137747755604ddd1d6eaa6f15cac14e000120c0558000483660a0000e08002800058aaadd78caac4ab7000965daadc0025974002a6f158a
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736417229489) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26e9bc40048000), (unpackWindows 10 3 5 0x1ccc2dd5aadc55b96e63aab0156cc140028000), c1736t⟩
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tl.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tr.values = true := by
  decide +kernel
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736417229489) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 3586277527
noncomputable def c1737tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccff3fc033f3cfc0f033c000000c0c300fc0
noncomputable def c1737tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30dcc37f31003700d0cc7331fff0031c0c4f31
noncomputable def c1737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1737tll c1737tlr
noncomputable def c1737trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff200cccf2f3c8ff20f373cdfc340cdc334c32
noncomputable def c1737trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c0cff33c3cfcfcc00f03cf0f30fcfc0f
noncomputable def c1737tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1737trl c1737trr
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1737t⟩
theorem c1737tll_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tll.values = true := by
  decide +kernel
theorem c1737tlr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tlr.values = true := by
  decide +kernel
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1737tll c1737tlr (by decide +kernel) c1737tll_closed c1737tlr_closed
theorem c1737trl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737trl.values = true := by
  decide +kernel
theorem c1737trr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737trr.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1737trl c1737trr (by decide +kernel) c1737trl_closed c1737trr_closed
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 3586293527
noncomputable def c1738tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4b2339cea900028007aa44b2203cea912c89e73aa4000003d5e500002b16794000000004000001eaf10000018b3c4000003f16794
noncomputable def c1738tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1914e2cfc3001533abf0c1914ceafc3001538b3f0c0054ce6ac30645203ab0c00549e6ac30645279ab0c1914ce6ac30
noncomputable def c1738tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683757616) c1738tlll c1738tllr
noncomputable def c1738tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55e22812a58fc59f122963f167c400000008a04a962b167c48a5879d5f10a964e757c48a5939d5f122962b167c4
noncomputable def c1738tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa9600075554b2357e2c94002d9f8b254b2367e2c952c8cd58b25000a7562c952c89d58b25000b3562c94002d5f8b25
noncomputable def c1738tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94249601) c1738tlrl c1738tlrr
noncomputable def c1738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727492024260) c1738tll c1738tlr
noncomputable def c1738trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa964d588d98a5939cd554a961d588d98a5875623662961e735552a5803cd55629600f35552a5879cd554a964e73555
noncomputable def c1738trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12c880ea4e2000a7abd228002ceaf48a000b8b3d22a29659f88d92a5957e236629655f88d92a5967e2364002800048a
noncomputable def c1738trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2376808630489) c1738trll c1738trlr
noncomputable def c1738trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1914ce739ab6452001e6ad91480f39ab645279ce6ad2c8e2cf4e24b2339a93892c89eaf4e24b233abd3880548000383
noncomputable def c1738trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1914bf1663f0152ac598fd914ab1663f0152fc598fc054ce7563f645203d58fc0549e7563f645279d58fd914ce7563f
noncomputable def c1738trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683801151) c1738trrl c1738trrr
noncomputable def c1738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1290803782882) c1738trl c1738trr
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2376727557461) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xb3f157e26ac1d587e2cac5a73a9e7501eb39ccf3980f3c59f3abcf57ce6a3cd403a80038000), (unpackWindows 7 3 5 0x9646296152c645202a40028000), c1738t⟩
theorem c1738tlll_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tlll.values = true := by
  decide +kernel
theorem c1738tllr_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tllr.values = true := by
  decide +kernel
theorem c1738tll_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683757616) c1738tlll c1738tllr (by decide +kernel) c1738tlll_closed c1738tllr_closed
theorem c1738tlrl_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tlrl.values = true := by
  decide +kernel
theorem c1738tlrr_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tlrr.values = true := by
  decide +kernel
theorem c1738tlr_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94249601) c1738tlrl c1738tlrr (by decide +kernel) c1738tlrl_closed c1738tlrr_closed
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727492024260) c1738tll c1738tlr (by decide +kernel) c1738tll_closed c1738tlr_closed
theorem c1738trll_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738trll.values = true := by
  decide +kernel
theorem c1738trlr_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738trlr.values = true := by
  decide +kernel
theorem c1738trl_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2376808630489) c1738trll c1738trlr (by decide +kernel) c1738trll_closed c1738trlr_closed
theorem c1738trrl_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738trrl.values = true := by
  decide +kernel
theorem c1738trrr_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738trrr.values = true := by
  decide +kernel
theorem c1738trr_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683801151) c1738trrl c1738trrr (by decide +kernel) c1738trrl_closed c1738trrr_closed
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1290803782882) c1738trl c1738trr (by decide +kernel) c1738trl_closed c1738trr_closed
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2376727557461) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
