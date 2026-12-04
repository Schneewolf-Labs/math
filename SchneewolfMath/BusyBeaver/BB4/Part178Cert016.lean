import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c1629M : Machine 4 := unpackMachine4 21228837377
noncomputable def c1629tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc3fc3ff0f033cf000c3c3033c03f0
noncomputable def c1629tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcdf3343cd3f343f13f33fcc03c4ccd
noncomputable def c1629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1629tll c1629tlr
noncomputable def c1629trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbc3333cff3ef0f833e3cf8cfe
noncomputable def c1629trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ffcffc0ffffcf03ff0ff0ff
noncomputable def c1629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1629trl c1629trr
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1629t⟩
theorem c1629tll_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tll.values = true := by
  decide +kernel
theorem c1629tlr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tlr.values = true := by
  decide +kernel
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1629tll c1629tlr (by decide +kernel) c1629tll_closed c1629tlr_closed
theorem c1629trl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629trl.values = true := by
  decide +kernel
theorem c1629trr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629trr.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1629trl c1629trr (by decide +kernel) c1629trl_closed c1629trr_closed
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 21228837457
noncomputable def c1630tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3cf00fc33f003c30f000c0c30f0c0cf0
noncomputable def c1630tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d03373f13fc7ff103c70f1f3f0ffcfff03f1
noncomputable def c1630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1630tll c1630tlr
noncomputable def c1630trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefff8c3e33fbcfecf34fcd3337ccd0f37fcd
noncomputable def c1630trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0fff3fff0fc0fff0cc03fc0ff0ff
noncomputable def c1630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1630trl c1630trr
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1630t⟩
theorem c1630tll_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tll.values = true := by
  decide +kernel
theorem c1630tlr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tlr.values = true := by
  decide +kernel
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1630tll c1630tlr (by decide +kernel) c1630tll_closed c1630tlr_closed
theorem c1630trl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630trl.values = true := by
  decide +kernel
theorem c1630trr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630trr.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1630trl c1630trr (by decide +kernel) c1630trl_closed c1630trr_closed
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 21228837477
noncomputable def c1631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf34ccdf3340f13ff3ffc0fc4cfc3fc3ff0f3c0030f0c0cf00fc3cfc
noncomputable def c1631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ffcfff0fff0fc0fff3ffc333ffbffe33fbfcd30fbc3ef3fb03f
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1631t⟩
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tl.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tr.values = true := by
  decide +kernel
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 23791557217
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff2f3cbfcd33c83f20f34ccdf3340f100c3c300fc4fcd
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ffffffcff03ff0ff0fffc33c0fcffe33fbcfefffbc3f
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 23791877217
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc0ffe3c0cfc03f3c334f0f2000c3f030003c4303e
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 748853257
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc33c3c4ccdf334f0cfc3030c00c3c30cc300f1
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 749013277
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf0c230f80023337ccd03080f13c33f0c0c30030f0c000ccc330f1
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 749173277
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13c33f0c03c430c00c3030f0c330c
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c308c3ef0fbccdf3c400d33340c2
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 749333277
noncomputable def c1637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3e30cf0c2f3340c200fb0f1fc300f1cc30030f0c030c3c30ccd
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1637t⟩
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  decide +kernel
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 749813277
noncomputable def c1638tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3340cf10c337f30c0cc30f30c003c7f00c3ccc3f33000cc000303c0c3f0300ccc0030c
noncomputable def c1638tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3ccf0333c3cc303e3330bccc20ccfbc0c200308c0c2ff3340ccd0f334fccdf00080cc2
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1638t⟩
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tl.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tr.values = true := by
  decide +kernel
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 749973277
noncomputable def c1639tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c1639tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd03034330d0fc343f310fc300c310ccc400f1
noncomputable def c1639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c1639tll c1639tlr
noncomputable def c1639trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f308c0c23c308ccc20cc080f023cf34ffcd00c083f02
noncomputable def c1639trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff333c0ccfc333cccc303e3cf08cfc23ff083c3e
noncomputable def c1639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c1639trl c1639trr
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1639t⟩
theorem c1639tll_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tll.values = true := by
  decide +kernel
theorem c1639tlr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tlr.values = true := by
  decide +kernel
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c1639tll c1639tlr (by decide +kernel) c1639tll_closed c1639tlr_closed
theorem c1639trl_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639trl.values = true := by
  decide +kernel
theorem c1639trr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639trr.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c1639trl c1639trr (by decide +kernel) c1639trl_closed c1639trr_closed
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 750133277
noncomputable def c1640tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc3f0f03f3c3fcf0fccc3ff30000c3f030ff0c0f0f0
noncomputable def c1640tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf34f0cd3f33433cd03c303f0c3ffc3fff00cc3000f1
noncomputable def c1640tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1640tll c1640tlr
noncomputable def c1640trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f08c0c23330803c20cc080f023ff340002030083f02
noncomputable def c1640trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fccc33333cccc3f330f0f8f03333f08303e030f8fc33
noncomputable def c1640tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c1640trl c1640trr
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1640t⟩
theorem c1640tll_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640tll.values = true := by
  decide +kernel
theorem c1640tlr_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640tlr.values = true := by
  decide +kernel
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1640tll c1640tlr (by decide +kernel) c1640tll_closed c1640tlr_closed
theorem c1640trl_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640trl.values = true := by
  decide +kernel
theorem c1640trr_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640trr.values = true := by
  decide +kernel
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c1640trl c1640trr (by decide +kernel) c1640trl_closed c1640trr_closed
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 750613277
noncomputable def c1641tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c33f00c00c30300c3ccc3f330cc030333030cc3c33000cc00030cc0c3f030c0cc33330
noncomputable def c1641tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf1cf3c4fcf1f33c70cf1333c43cf1c03c7f30c003c7330cf0c30330c3cc300cf1
noncomputable def c1641tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c1641tll c1641tlr
noncomputable def c1641trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f2f00c800f2ff3373ccd3f334c032f33370ccd33337f0cdf0334f0cd033343ccd
noncomputable def c1641trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3fc3ccfcf33c0ccf33efccf8f0f30ccfbccf20c0fb0cf2f03c80cf2333cb333e
noncomputable def c1641tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1641trl c1641trr
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1641t⟩
theorem c1641tll_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tll.values = true := by
  decide +kernel
theorem c1641tlr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tlr.values = true := by
  decide +kernel
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c1641tll c1641tlr (by decide +kernel) c1641tll_closed c1641tlr_closed
theorem c1641trl_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641trl.values = true := by
  decide +kernel
theorem c1641trr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641trr.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1641trl c1641trr (by decide +kernel) c1641trl_closed c1641trr_closed
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 750773277
noncomputable def c1642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f0cfc30c31c03030c00c3c30003330c
noncomputable def c1642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0f2c3c8c3ef334032c3c4c0d3337c32
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1642t⟩
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tl.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tr.values = true := by
  decide +kernel
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 750933277
noncomputable def c1643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3303c8ccdf3370f203c4f0cfc3030c00c3c30cc330f1
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1643t⟩
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  decide +kernel
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 751893277
noncomputable def c1644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f13334cccf3300f1cc30f0c00c3c300c33f0c
noncomputable def c1644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff330f8c3303cb0f2c0fbc33
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1644t⟩
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tl.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tr.values = true := by
  decide +kernel
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 748853297
noncomputable def c1645tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c33f00c00c30300c3ccc3f330cc030333030cc3c33000cc00030cc0c3f030c0cc33330
noncomputable def c1645tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf1cf3c4fcf1f33c70cf1333c43cf1c03c7f30c003c7330cf0c30330c3cc300cf1
noncomputable def c1645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c1645tll c1645tlr
noncomputable def c1645trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33e0ccfb333eff3373ccd3f334303ef33370ccd33337f0cdf0334f0cd033343ccd
noncomputable def c1645trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3f33ccfcf3c33cff0f3033ccccf3f03cf00f3303ccf033300cfc033003ccf0f3
noncomputable def c1645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c1645trl c1645trr
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1645t⟩
theorem c1645tll_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tll.values = true := by
  decide +kernel
theorem c1645tlr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tlr.values = true := by
  decide +kernel
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c1645tll c1645tlr (by decide +kernel) c1645tll_closed c1645tlr_closed
theorem c1645trl_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645trl.values = true := by
  decide +kernel
theorem c1645trr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645trr.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c1645trl c1645trr (by decide +kernel) c1645trl_closed c1645trr_closed
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 748853337
noncomputable def c1646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33cccf03030c3c33ff00033f3000c3c30f3c0c0c
noncomputable def c1646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccf3ef0cff333f37fcd03c4ccdf334c3e
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1646t⟩
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tl.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tr.values = true := by
  decide +kernel
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 748853357
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c0fc33fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3333fccc3c3e3c0ccfc333cf34ffcd03034f0cd3f334303e
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 749013377
noncomputable def c1648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4ccdf330f0cfc33fccf033cf0ffc033000c3c30fcc030c
noncomputable def c1648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff33cccc33f0cff333cf8c3ef0f80023f37fcd00fbf3e
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1648t⟩
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tl.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tr.values = true := by
  decide +kernel
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 749173377
noncomputable def c1649tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff303c3c03330fccc03f300f0c3fc30000c03030fc0c00330
noncomputable def c1649tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc33f00cff030330cfcfc0fff03f3c3fcf03cfc3fff0
noncomputable def c1649tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1649tlll c1649tllr
noncomputable def c1649tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf31003c7f3ccfff300331ffc33f0cc03c303f0c3fc33fccc
noncomputable def c1649tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33334f0cdfc3340ccd33c3400cd30034cc0d30c34c0cd
noncomputable def c1649tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1649tlrl c1649tlrr
noncomputable def c1649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c1649tll c1649tlr
noncomputable def c1649trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc020c3083fcd3ff37ffcd3cf37f3cdff334c3cd0cf34cfcd
noncomputable def c1649trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf83c3e3f0fbfc3e3c0fbf03e0cf083fc20c0f80c3e
noncomputable def c1649trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c1649trll c1649trlr
noncomputable def c1649trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf333fccccfc33ff0cc3333ffcf8f033fccf83f3e3fcfbf033
noncomputable def c1649trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffccf3f3fcfccfff3fc3ccfcf33fccfff333c3cffcf3
noncomputable def c1649trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c1649trrl c1649trrr
noncomputable def c1649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c1649trl c1649trr
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1649t⟩
theorem c1649tlll_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tlll.values = true := by
  decide +kernel
theorem c1649tllr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tllr.values = true := by
  decide +kernel
theorem c1649tll_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1649tlll c1649tllr (by decide +kernel) c1649tlll_closed c1649tllr_closed
theorem c1649tlrl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tlrl.values = true := by
  decide +kernel
theorem c1649tlrr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tlrr.values = true := by
  decide +kernel
theorem c1649tlr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1649tlrl c1649tlrr (by decide +kernel) c1649tlrl_closed c1649tlrr_closed
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c1649tll c1649tlr (by decide +kernel) c1649tll_closed c1649tlr_closed
theorem c1649trll_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649trll.values = true := by
  decide +kernel
theorem c1649trlr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649trlr.values = true := by
  decide +kernel
theorem c1649trl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c1649trll c1649trlr (by decide +kernel) c1649trll_closed c1649trlr_closed
theorem c1649trrl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649trrl.values = true := by
  decide +kernel
theorem c1649trrr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649trrr.values = true := by
  decide +kernel
theorem c1649trr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c1649trrl c1649trrr (by decide +kernel) c1649trrl_closed c1649trrr_closed
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c1649trl c1649trr (by decide +kernel) c1649trl_closed c1649trr_closed
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 749493377
noncomputable def c1650tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fcc0cf0f3c033000c0c30f0c0f30
noncomputable def c1650tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x337fcc03c7f0cf03030c3c33ccc
noncomputable def c1650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1650tll c1650tlr
noncomputable def c1650trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e00f8c3ef0fbfcdf3343cd3f34002
noncomputable def c1650trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cc33300ccc33f0ccf33
noncomputable def c1650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1650trl c1650trr
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1650t⟩
theorem c1650tll_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tll.values = true := by
  decide +kernel
theorem c1650tlr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tlr.values = true := by
  decide +kernel
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1650tll c1650tlr (by decide +kernel) c1650tll_closed c1650tlr_closed
theorem c1650trl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650trl.values = true := by
  decide +kernel
theorem c1650trr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650trr.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1650trl c1650trr (by decide +kernel) c1650trl_closed c1650trr_closed
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 749813377
noncomputable def c1651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccdff33f0cf3300f10c33ff0f033f3000c3c30f3c0f0c
noncomputable def c1651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffccf3330cfc33fccfc3e3cf803eff3400230fbf3e
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1651t⟩
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tl.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tr.values = true := by
  decide +kernel
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 749973377
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33400d3334031f333fcc03c4f0cf03030cf3c0030f0c3f30ffc3f0c
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf3f0cff3e30ccf33f0f803e30f8c02ff340023c08f3e
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 750133377
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccdff33f0cf3300f10c33ff0f033f3000c3c30f3c0f0c
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffccf3330cfc33fccfc3e3cf803eff3400230fbf3e
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 750293377
noncomputable def c1654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x337fcc03c7f0c0c30f0cf333ff0fcc3cf00cc003030c3c303cc3c0c
noncomputable def c1654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc3300ccc333cccf3e30fbc3e000bccd3f37fcd00fbf3e
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1654t⟩
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tl.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tr.values = true := by
  decide +kernel
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 750613377
noncomputable def c1655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x337fcc03c7f0c0c30f0cf333ff0fcc3cf00cc003030c3c303cc3c0c
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf3f0cff3e30ccf33f0f803e30fbfcdf334fcd00c8f3e
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1655t⟩
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tl.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 750773377
noncomputable def c1656tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00cfcfc0fff0fffc3f0f0000c3f0303c3c0f3f0
noncomputable def c1656tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd0fcc400f1fc034ff0c3cc300f0c0fc303331
noncomputable def c1656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c1656tll c1656tlr
noncomputable def c1656trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f2fff340c323c3c83fcd0cf34f3cdfcf34ffcd
noncomputable def c1656trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcccf3330fcccf0330c0f80c3e0f0f83333
noncomputable def c1656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c1656trl c1656trr
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1656t⟩
theorem c1656tll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tll.values = true := by
  decide +kernel
theorem c1656tlr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlr.values = true := by
  decide +kernel
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c1656tll c1656tlr (by decide +kernel) c1656tll_closed c1656tlr_closed
theorem c1656trl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trl.values = true := by
  decide +kernel
theorem c1656trr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trr.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c1656trl c1656trr (by decide +kernel) c1656trl_closed c1656trr_closed
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 751093377
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccdff33f0cf3300f10c33ff0f033f3000c3c30f3c0f0c
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffccf3330cfc33fccfc3e3cf803eff3403230fbf3e
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 751573377
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccdff33f0cf3300f10c33ff0f033f3000c3c30f3c0f0c
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffccf3330cfc33fccfc3e3cf803eff3403230fbf3e
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 751733377
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccdff33f0cf3300f10c33ff0f033f3000c3c30f3c0f0c
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff33cccc33f0cff333cf8c3ef0f83f200c80f200fbf3e
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 751893377
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd03c4ccdf330f0cfc33fccf033ff03033f3000c3c30f3c030c
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3fccfc333ccc0f3fcfbc3e3cf803eff3403230f8c33
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 748853437
noncomputable def c1661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cf3f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c1661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fcccfcdff37ccd03c4ccd0f34c3e
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1661t⟩
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tl.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tr.values = true := by
  decide +kernel
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 748853457
noncomputable def c1662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cfccdf3c4ccd30fbf3c03c433c00c3c303cf0cf1
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1662t⟩
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  decide +kernel
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 749013477
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f3cfcf00f1c0f033c00c3030f0c333c
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f308c3ef0f8c02f3c4ccdf334cc2
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 749173477
noncomputable def c1664tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300ccc33c303f0c3fc303c0c3f030000c03030cc0c03c30
noncomputable def c1664tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0033c30cf3c33cff3c3f03c3ccc3f330fc3c3fc3c
noncomputable def c1664tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209712) c1664tlll c1664tllr
noncomputable def c1664tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc3130cc4c031f00c4cc31cfcf0ff3c3ccf3f33c0fcf3ff3c
noncomputable def c1664tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3034c00df0034cc0d033c4ccf1003c4c0f1f03c7ccf1
noncomputable def c1664tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246577) c1664tlrl c1664tlrr
noncomputable def c1664tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c1664tll c1664tlr
noncomputable def c1664trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccdf3334f0cdfc3340ccdf033430cdf0c3400cd3033730cd
noncomputable def c1664trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc0bf002cf00bfc023cf37f3cdcf334fccdff3373002
noncomputable def c1664trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1664trll c1664trlr
noncomputable def c1664trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf08fcc2ff308f3c2fc3083cc20c30b30c23c30b3cc2
noncomputable def c1664trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3ccfc333ccccf0f30ccfb333ecc0f83c3ecf0f8f033
noncomputable def c1664trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1664trrl c1664trrr
noncomputable def c1664tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c1664trl c1664trr
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c1664t⟩
theorem c1664tlll_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tlll.values = true := by
  decide +kernel
theorem c1664tllr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tllr.values = true := by
  decide +kernel
theorem c1664tll_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209712) c1664tlll c1664tllr (by decide +kernel) c1664tlll_closed c1664tllr_closed
theorem c1664tlrl_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tlrl.values = true := by
  decide +kernel
theorem c1664tlrr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tlrr.values = true := by
  decide +kernel
theorem c1664tlr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246577) c1664tlrl c1664tlrr (by decide +kernel) c1664tlrl_closed c1664tlrr_closed
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c1664tll c1664tlr (by decide +kernel) c1664tll_closed c1664tlr_closed
theorem c1664trll_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664trll.values = true := by
  decide +kernel
theorem c1664trlr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664trlr.values = true := by
  decide +kernel
theorem c1664trl_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1664trll c1664trlr (by decide +kernel) c1664trll_closed c1664trlr_closed
theorem c1664trrl_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664trrl.values = true := by
  decide +kernel
theorem c1664trrr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664trrr.values = true := by
  decide +kernel
theorem c1664trr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1664trrl c1664trrr (by decide +kernel) c1664trrl_closed c1664trrr_closed
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c1664trl c1664trr (by decide +kernel) c1664trl_closed c1664trr_closed
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 749333477
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3e30cfcc2f334cc2c0fb0f1fcf00f1ccf0030f0c033c3cf0ccd
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 749813477
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc33f334cc2f30bf3c03c433c00c3c303cf0ccd
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 749973477
noncomputable def c1667tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc340c0d0cc343f3c030f0333c003c7f3f0fc3c3fcf0fccc00030fc0c3fc30ffcc3fff0
noncomputable def c1667tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff333f0ccf3330f0f8ffc20c0f8f0333f3083f023c308ffcd3f334f3cd0cc08f3c2
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1667t⟩
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667tl.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667tr.values = true := by
  decide +kernel
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 750133477
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080f13337ccd0cf0f3c00c3c30f0f3f3c
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cc33ef308c3ef0f8f3e
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 750613477
noncomputable def c1669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3333cbccdf0cbcf203c4f3cfcf3c3c00c3c300cf0ccd
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1669t⟩
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  decide +kernel
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 750773477
noncomputable def c1670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c3c3030f033c
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcf230fbc32f034ccdf334cf2
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1670t⟩
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 750933477
noncomputable def c1671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cfcf2f334cf230fbf3c03c433c00c3c303cf0ccd
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1671t⟩
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  decide +kernel
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 748853497
noncomputable def c1672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc3e3337ccdf0ccf3cfcf3c3c00c3c300cf00f1
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1672t⟩
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  decide +kernel
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 3308853537
noncomputable def c1673tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12c98e3aba40000aee1e500003fb8794000a01eae90000770f18000000000600a9380001800001abbc6000000f57794
noncomputable def c1673tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64d3dc3fac1934eaefeb00153dc3fac1934c74aeb001523d2bac19348f4aeb001531d2bac0054eaefeb0
noncomputable def c1673tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1291113966500) c1673tlll c1673tllr
noncomputable def c1673tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a6a38c63a269a80038e89a6a01c63a0a963fb87cc9a591d5df30a962bb87cc9a58aee1f326963fb87cc
noncomputable def c1673tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4b2777f70952c9e95dc25000b77f70940548003d1d0000000ca040005de32810001878ca04002e95dc25
noncomputable def c1673tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652886997224) c1673tlrl c1673tlrr
noncomputable def c1673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727534893004) c1673tll c1673tlr
noncomputable def c1673trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a5838e9576696007a55d2a5838e9575934c631d554b2787f70959348071d5564d238c7554a96007a55d
noncomputable def c1673trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0001238a9661fd9e19a5987f6784a965dfd9e19a5918e9574a96695d9e19a59a5767866965dfd9e1
noncomputable def c1673trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727533725021) c1673trll c1673trlr
noncomputable def c1673trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64d238eaaac054800038364d201eaaad2c9eaef4f6000bdc3d2392c98f4a4f64b271d293d92c9f70f4f6
noncomputable def c1673trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64d2fee18fd934abb863f0152fee18fd934c75763f01523d5d8fd9348f5763f01531d5d8fc054abb863f
noncomputable def c1673trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1732153420459) c1673trrl c1673trrr
noncomputable def c1673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 783217806) c1673trl c1673trr
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 773839909) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x187f6efee95d8c7438e803d3fb857711d5c7abc6311c6201c7b87eaef8e943d280018000), (unpackWindows 7 3 5 0x964e696152c64d202a40028000), c1673t⟩
theorem c1673tlll_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tlll.values = true := by
  decide +kernel
theorem c1673tllr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tllr.values = true := by
  decide +kernel
theorem c1673tll_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1291113966500) c1673tlll c1673tllr (by decide +kernel) c1673tlll_closed c1673tllr_closed
theorem c1673tlrl_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tlrl.values = true := by
  decide +kernel
theorem c1673tlrr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tlrr.values = true := by
  decide +kernel
theorem c1673tlr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652886997224) c1673tlrl c1673tlrr (by decide +kernel) c1673tlrl_closed c1673tlrr_closed
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727534893004) c1673tll c1673tlr (by decide +kernel) c1673tll_closed c1673tlr_closed
theorem c1673trll_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673trll.values = true := by
  decide +kernel
theorem c1673trlr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673trlr.values = true := by
  decide +kernel
theorem c1673trl_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727533725021) c1673trll c1673trlr (by decide +kernel) c1673trll_closed c1673trlr_closed
theorem c1673trrl_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673trrl.values = true := by
  decide +kernel
theorem c1673trrr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673trrr.values = true := by
  decide +kernel
theorem c1673trr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1732153420459) c1673trrl c1673trrr (by decide +kernel) c1673trrl_closed c1673trrr_closed
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 783217806) c1673trl c1673trr (by decide +kernel) c1673trl_closed c1673trr_closed
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 773839909) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 16108853537
noncomputable def c1674tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0fffc3fcf000fc3f3f0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c1674tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc40cfc0f3f003fc0fcf0ff3c3f0f0333c3ccf030fc
noncomputable def c1674tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61500) c1674tll c1674tlr
noncomputable def c1674trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcdfff37fccd3cf37f3cd3c337f0cdff037f30dffc34fccd
noncomputable def c1674trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffcff333c3fcfcff3c0ccfc330f0f833fe0fff8f333
noncomputable def c1674tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1674trl c1674trr
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1674t⟩
theorem c1674tll_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674tll.values = true := by
  decide +kernel
theorem c1674tlr_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674tlr.values = true := by
  decide +kernel
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61500) c1674tll c1674tlr (by decide +kernel) c1674tll_closed c1674tlr_closed
theorem c1674trl_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674trl.values = true := by
  decide +kernel
theorem c1674trr_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674trr.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1674trl c1674trr (by decide +kernel) c1674trl_closed c1674trr_closed
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 17388853537
noncomputable def c1675tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7b5e01e2ad1ed78137ab42ade01e2ad0002eebbaac000b7aeeab0002e2bbaac2ade04dead000057758947b6600012300000f1589400018ac460000000001802ace0000601ed380001800001bac46000028078aac
noncomputable def c1675tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x16f68009bcc5bdb5dd76f1af6d775dbc6bda3c576f00558f15dbc5bda3c576f0055d775dbc5bda9bd76f1ed7eebbab401569bd76f1ed7e2bbab47b5f7aeead0ab7e2bbab42adfbaeead1af6a6f5dbc
noncomputable def c1675tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736552008372) c1675tll c1675tlr
noncomputable def c1675trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xab7e2bb6d62adf7aedb59ed7debb6d62ade01e1b59ed780006a67b5e04ddb59ed780786d6000b8ac5639af68003c1d000a00016380558003c1d0000000ca0400056232815bda000f074002eeb158e
noncomputable def c1675trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1af6d7757ef6bda3c55fbd6f6d7757ef6bda9bd5fbdaf680039e35bda9bd5fbd6f68f157ef6bda0025f7c0558f157c701575dd5f1c05580003832adfbaedb59ed7eebb6d66bda0000e0d6f680039e3
noncomputable def c1675tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119535670998) c1675trl c1675trr
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1852875774924) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6ebbc5777aec03c0137aeea3c5537aeeb1c56200240018000), (unpackWindows 7 3 5 0xf6bcab7b5ed5bda02ac0028000), c1675t⟩
theorem c1675tll_closed : every (GhostNGram.checkLocal c1675M c1675S 2) c1675tll.values = true := by
  decide +kernel
theorem c1675tlr_closed : every (GhostNGram.checkLocal c1675M c1675S 2) c1675tlr.values = true := by
  decide +kernel
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 2) c1675tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736552008372) c1675tll c1675tlr (by decide +kernel) c1675tll_closed c1675tlr_closed
theorem c1675trl_closed : every (GhostNGram.checkLocal c1675M c1675S 2) c1675trl.values = true := by
  decide +kernel
theorem c1675trr_closed : every (GhostNGram.checkLocal c1675M c1675S 2) c1675trr.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 2) c1675tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119535670998) c1675trl c1675trr (by decide +kernel) c1675trl_closed c1675trr_closed
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 2) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1852875774924) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 748853557
noncomputable def c1676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3ffc0cf0f3cfcf3cf0ffc033000c3c30fcc3c3c
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccf3ef0cff333f37fcd0334ccdf334c3e
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1676t⟩
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tl.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 2028853577
noncomputable def c1677tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cd3cfc7f3f1fc3c400f13c3c433f13ccf3c0f00ccf3f030000c3c030303c3f33c
noncomputable def c1677tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30ffc03cf033fc0cc330f3f3f80cfe0f3f8f0fe0c0fbf03efc3fbfcfe
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1677t⟩
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tl.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tr.values = true := by
  decide +kernel
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 3308853577
noncomputable def c1678t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f333fb303e033f8f0333c33400f1303c4333c000c3f030cccf0303e
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c1678t⟩
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678t.values = true := by
  decide +kernel
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 5868853577
noncomputable def c1679tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f4dd36c0002d3749ac000b6dd26b000280769ac00014dd0601ec8800048c00000000600ab38000180cb0e00006032c8800048c
noncomputable def c1679tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ae34dd13b0abc8076db07b3201db6c32cc8076db02af36dd36c1eccdb74db07b334dd36c32ccd374db0001f6dd36c32ccdb74db0
noncomputable def c1679tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737882361264) c1679tlll c1679tllr
noncomputable def c1679tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x156000ec772c880764ec0000000ca040006e83281cb236dd13b0ab880764eccb234dd13b0ab8db744ec7b236dd13b1ec880764ec
noncomputable def c1679tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x66583b6e9940558edba6503d83b6e9957960edba6503d9ba6e9957966e9ba656658000ec740006e9ba3d0157ba6e9959966e9ba65
noncomputable def c1679tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620813298461) c1679tlrl c1679tlrr
noncomputable def c1679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2115493119212) c1679tll c1679tlr
noncomputable def c1679trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5e59ba273199960009cc60157ba273180f66e89cc600003b4de580f60009cc6000b4dd1638002db7458e0001ba4de597960009cc6
noncomputable def c1679trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7b334dd189decc8000627cb32000189cabcd37462766583b27318055800038301563b273180f60ec9cc65e583b273199960000383
noncomputable def c1679trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1758368144582) c1679trll c1679trlr
noncomputable def c1679trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x157ba6e34c007d37464f001f6dd193c007807664f2af201d989decc80766272af36dd189deccdb74627cb336dd189f2cc8076627
noncomputable def c1679trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x199600038db66583b6e34c0f600038db5e58000e36c0f60edb8d35e59ba6e34d9966e9b8d301563b6e34d7960edb8d3
noncomputable def c1679trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66151102675) c1679trrl c1679trrr
noncomputable def c1679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3490956396071) c1679trl c1679trr
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3b6f74d8076b6e94dd00018000), (unpackWindows 10 3 5 0x32ccbd992af2003d9962f2c03d802ac0028000), c1679t⟩
theorem c1679tlll_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tlll.values = true := by
  decide +kernel
theorem c1679tllr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tllr.values = true := by
  decide +kernel
theorem c1679tll_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737882361264) c1679tlll c1679tllr (by decide +kernel) c1679tlll_closed c1679tllr_closed
theorem c1679tlrl_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tlrl.values = true := by
  decide +kernel
theorem c1679tlrr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tlrr.values = true := by
  decide +kernel
theorem c1679tlr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620813298461) c1679tlrl c1679tlrr (by decide +kernel) c1679tlrl_closed c1679tlrr_closed
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2115493119212) c1679tll c1679tlr (by decide +kernel) c1679tll_closed c1679tlr_closed
theorem c1679trll_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679trll.values = true := by
  decide +kernel
theorem c1679trlr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679trlr.values = true := by
  decide +kernel
theorem c1679trl_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1758368144582) c1679trll c1679trlr (by decide +kernel) c1679trll_closed c1679trlr_closed
theorem c1679trrl_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679trrl.values = true := by
  decide +kernel
theorem c1679trrr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679trrr.values = true := by
  decide +kernel
theorem c1679trr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66151102675) c1679trrl c1679trrr (by decide +kernel) c1679trrl_closed c1679trrr_closed
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3490956396071) c1679trl c1679trr (by decide +kernel) c1679trl_closed c1679trr_closed
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 9708853577
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf103034333cfcfc3fff00fcf3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3f0ccf3333fccc3c3e033f8ffcd3f334f3cd0c0f8f033
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 12268853577
noncomputable def c1681tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccf3fc3c0ccf3fff0ff3c3f3f0fc0f3ff3000cc3f3300f0c000300c0c3f030ff0c3f0f0
noncomputable def c1681tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333e0c0f83c3e3cf34f0cd3f334ffcd033c7fffc003c7fcfcffcf3f0fcfcff000cd
noncomputable def c1681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c1681tll c1681tlr
noncomputable def c1681trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03cfff30003cfcf33fcccf0f33cfccfc33000ccf0333cff8f0fe033f8fcfe3fff8f333
noncomputable def c1681trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcfff33ff3cfffc3c3f0f3fc3ff0cf3cc3ffc0f0cc3c3c0ffc03c0c0f3f03ff30f
noncomputable def c1681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c1681trl c1681trr
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1681t⟩
theorem c1681tll_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tll.values = true := by
  decide +kernel
theorem c1681tlr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tlr.values = true := by
  decide +kernel
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c1681tll c1681tlr (by decide +kernel) c1681tll_closed c1681tlr_closed
theorem c1681trl_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681trl.values = true := by
  decide +kernel
theorem c1681trr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681trr.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c1681trl c1681trr (by decide +kernel) c1681trl_closed c1681trr_closed
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 16108853577
noncomputable def c1682tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc334f0f1fc3c4f0cd3ccf3f33c000c3f0300ccf000f1
noncomputable def c1682tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfff0330ccfcf33f3f3fbfcfefc0f80cfe0f3f8f033
noncomputable def c1682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1682tl c1682tr
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1682t⟩
theorem c1682tl_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tl.values = true := by
  decide +kernel
theorem c1682tr_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tr.values = true := by
  decide +kernel
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1682tl c1682tr (by decide +kernel) c1682tl_closed c1682tr_closed
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 18668853577
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fbf0fe3c337f0cd0c0f8f33cfccf3f03c000c3f0300ccf000f1
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff0f3fc0fc333f3c0cff0330f3f8fcfeff3f8f0f3
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 22508853577
noncomputable def c1684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccd3f33400f1033c4f0cdfc0f0333c000c3f03000cc3f33c
noncomputable def c1684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfcfcf3fc0fc333f3f3f8f0330ccf8f0fe033f8f0f3
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1684t⟩
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tl.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tr.values = true := by
  decide +kernel
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 23788853577
noncomputable def c1685t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f0c0f80cfe3c0cc00f1000c3f0300ccf0f0cd
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1685t⟩
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685t.values = true := by
  decide +kernel
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 25068853577
noncomputable def c1686tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f803fe003c4f0cd0c0f83cfc0cff0333c000c3f0300c3f03ffc
noncomputable def c1686tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc3cff00ffc33ff0ccfc30ff3c0cc03f303fcc0cff
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1686t⟩
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tl.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tr.values = true := by
  decide +kernel
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
