import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part047
noncomputable def c481M : Machine 4 := unpackMachine4 8896780667
noncomputable def c481tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x310c0f03c3c03cf033000000030000f0003f00
noncomputable def c481tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff08ff020cf08fc02000f40c3d3c008f302
noncomputable def c481tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c481tll c481tlr
noncomputable def c481trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fcfccf33f3cfc0f3f30cfc333f3cccf0f3
noncomputable def c481trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c33cf33f3ccccff3fccfff33033cc3cf
noncomputable def c481tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c481trl c481trr
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c481t⟩
theorem c481tll_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tll.values = true := by
  decide +kernel
theorem c481tlr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tlr.values = true := by
  decide +kernel
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c481tll c481tlr (by decide +kernel) c481tll_closed c481tlr_closed
theorem c481trl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trl.values = true := by
  decide +kernel
theorem c481trr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trr.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c481trl c481trr (by decide +kernel) c481trl_closed c481trr_closed
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 2) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 142060667
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc703f1c03c70031003c7c0f1fc3f030fccc3f0303c000003000cc0f00031
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00ef000cf002c03f7c0fd3c038303dcc0f4003d3cfc7f3f1c00f400fd
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 270060667
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f100fc703f1c03c70031003c7c0f1fc3f030fccc3f0303c000003000cc0f00031
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc000fc003fc038f0023c0380003c03f7303d003f7003dfcfc4003d0c0f7c0fd
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 2) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 398060667
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03bc003003f4003d0c0f4f002003c430fc000c4f0000000030000c0f003f1
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 526060667
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ef000c00fd000f4303d3c0080031003c4303c0000030000c3f003f1
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 782060667
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc40031cc0c400f10c0f030fc0000030003c003f0fc
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00ccf0023c03bf00ecc0f400fdfcfc4003d0c0f7c0fd
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 910060667
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f1000f400f100fc4f3f10c3f3f0fc0000030000c0f00031
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cfc033cc0ccf0333c008f00ecc0f400fdf03f7f00e
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 2) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 1038060667
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d0c0f400f10f3f0003100fc4ffc00c0f0f0c00000030003cf0030fc
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fcfcff3f00cfc0f3f33ccf00e3cc380cfd0fcf400fd3c008ff0e
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 1166060667
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3d003f4303d00fc4003d0ccf43cfc000c4303c0000030000c3f000f1
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fcfcff3f00cfc0f3f33ccf00e3cc38f3c23c008f0c23ff08ff0e
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 302060667
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f100fc703f1c03c70031003c7c0f1fc3f030fccc3f0303c000003000cc0f00031
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f003c000fc003fc0f8f0023c0f80003c03f7303d003f7003dfcfc4003d0c0f7c0fd
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 558060667
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03efc00c00fd000f4303d3c0080031003c4303c0000030000c3f003f1
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 2) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 942060667
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03efc0cc00fd000f4303d3c0080031003c4303c0000030000c3f003f1
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 1070060667
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0ccf03efc0f800fd000f4303d3c00800f1fc3f000310c3f000000c000303c3c3f003f1
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 2) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 78220667
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc0ef03b03df3c403df00b0f1c0c40f1f0f00003000c3c00c4cf1
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 142220667
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc0ef03b03df3c403df00b0f1c0c40f1f0f00003000c3c00c4cf1
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 398220667
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f7c0230380310000c0030f00f1
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 718220667
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0ef03b03df3c403df00b0f1c0c40f1f0f00003000c3c00c4cf1
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 782220667
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc4f3f100fc73031003c433f1fc3f030fc3c3f0f0000000030000c0f00031
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc033f00ccf00e0c03b300efc038c0fdf03f7303d000f4303d003f4f002
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 1038220667
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f3c00c40f13300fc00000c003c00c3c
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f3ff08c0ef00bf02f308f0e
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 1310220667
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f7c0230380310000c0030f00f1
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 2590220667
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f7c0230380310000c0030f00f1
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 3870220667
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c002f008c0e00c40f10000c0030f003d
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 7710220667
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f7c0230380310000c0030f00f1
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 8990220667
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f7c0230380310000c0030f00f1
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 10270220667
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c002f008c0e00c40f10000c0030f003d
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 14110220667
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00f7c0230380310000c0030f00f1
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 15390220667
noncomputable def c507tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfcf3f0c3c0000c00f003c3c
noncomputable def c507tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf43f1ffc40f100c4c31f0c7cf1
noncomputable def c507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c507tll c507tlr
noncomputable def c507trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008ffdfff7cfdf0f40fd33f43fd
noncomputable def c507trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cfc03ff03bcceff38c3f
noncomputable def c507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c507trl c507trr
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c507t⟩
theorem c507tll_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tll.values = true := by
  decide +kernel
theorem c507tlr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tlr.values = true := by
  decide +kernel
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c507tll c507tlr (by decide +kernel) c507tll_closed c507tlr_closed
theorem c507trl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507trl.values = true := by
  decide +kernel
theorem c507trr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507trr.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c507trl c507trr (by decide +kernel) c507trl_closed c507trr_closed
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 20510220667
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33130f0f3c00c40c00000c003c00cc0
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e3c3bf0200f433df00bcc2
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 21790220667
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00f7c0230380310000c0030f00f1
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 23070220667
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf403103c4c3c0000c003c00f3c
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e3c380c2f008302fc0bcc2
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 174220667
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0fb03df3c403df00b0f1c0c40f1f0f00003000c3c00c4cf1
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 2622220667
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f7c0230f80310000c0030f00f1
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 7742220667
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30f8f3efc0803df00bcc200c4c3c3cf03000000c003c000f1
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 9022220667
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4f3c00c4cc00000c003c00c3c
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e3cfbf0200f433df00bcc2
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 10302220667
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc3e3cfbf02f008302f30803d00c40f130f00003000f003cf0002
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 14142220667
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00f7c0230f80310000c0030f00f1
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 15422220667
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fd0fc403d30f4ffc00c4c3c0000c0033f00f1
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3fbffe03ffc0230f8ffdf3f43fdfff7c3e
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 16702220667
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00f7c0230f80310000c0030f00f1
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 20542220667
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c3cf003133003c00000c003c00fc0
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff08c3e3cfbf0200f433df00bcc2
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 21822220667
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00c40f10fc4cfc0000c0030f0ffc
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33ffcfef008c3ef0fbffe
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 23102220667
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200c40f100f4c3c0000c003c00f3c
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e3cf83c20c0bf02f30bfc2
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 2561580667
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff008c0f00f4cf1f3c703d03c4031c0c4c3c0000c00f0f30f1
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 3969580667
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c7c3c0000c0030f0031
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303fc0200f703dc008c03
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 4225580667
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f300c00ff00b002300800300f403103c403c0000c0030f0002
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 4289580667
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f002f008c0300c40f10000c0030f003d
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 5185580667
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f003303f03df3c403df00b0f1c0c40f1f0f00003000c3c00c4cf1
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 5249580667
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f003303f03df3c403df00b0f1c0c40f1f0f00003000c3c00c4cf1
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 5505580667
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f7c02c00c0310000c0030f00f1
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 5633580667
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c003300bc02c00c0f100f4c3c0000c0000c4002
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 5825580667
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f033303f03df3c403df00b0f1c0c40f1f0f00003000c3c00c4cf1
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 6145580667
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f3c00c40f13300fc00000c003c00c3c
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3f0f3cfccc0fff0b033f00bf02f30b333
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 6273580667
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f30bf0200f7c020308f3c00c4f000000c0030f00f1
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf0f0fcf3f3303f33303cf0333f0bfc20ccf0f3
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 7681580667
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c03d300bc0230f00310000c0000f00f1
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 8961580667
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03df0080310000c0030f00f1
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 10244780667
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f7c0200380310000c0030f00f1
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 10247980667
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f7c0200380310000c0030f00f1
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 10260780667
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f7c0200380310000c0030f00f1
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 10263980667
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f7c0200380310000c0030f00f1
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 10276780667
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f7c0200f80310000c0030f00f1
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 10279980667
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d0fc7c3103c403d00c4cfc3ff3c000000c0030f0c31
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcfe30fbc3efffbffdf0083fd33f7cfd3ff403e
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 10292780667
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33130f0f3c00c40c00000c003c00cc0
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c03e303ff0200f433df00bcc2
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 10295980667
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f7c0200f80310000c0030f00f1
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 11585580667
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc02000c00f00c40f10000c0030f003d
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 11649580667
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc02000c00f00c40f10000c0030f003d
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 11905580667
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc02000c00f00c40f10000c0030f003d
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 11969580667
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc02000c00f00c40f10000c0030f003d
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 12033580667
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c002f00800300c40f10000c0030f003d
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 12225580667
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc0200cc00f00c40f10000c0030f003d
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 12545580667
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33130f0f3c00c40c00000c003c00cc0
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f00cc00f303ff0200f433df00bcc2
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 12609580667
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc0200cc00f00c40f10000c0030f003d
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 12673580667
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf403103c4c3c0000c003c00f3c
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c00f303c033fc080c2f308333
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 15406380667
noncomputable def c552tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c43ffc000c4303c000003000fc00033fc
noncomputable def c552tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f430fd3c3f4f03d003c40ff1000f7f03d
noncomputable def c552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c552tll c552tlr
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffff0fffcffc303f3cff8fffefc0fcf0023fff7fffd03ff433fd3cff7f3fd0fff4f0fe
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c552t⟩
theorem c552tll_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tll.values = true := by
  decide +kernel
theorem c552tlr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tlr.values = true := by
  decide +kernel
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c552tll c552tlr (by decide +kernel) c552tll_closed c552tlr_closed
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 18049580667
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330ff03df3c403df00b0f1c0c40f1f0f00003000c3c00c4cf1
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 23047980667
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f7c0203380310000c0030f00f1
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 23060780667
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0338c3ffc0803df00bcc200c4c3c3cf03000000c003c000f1
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 23063980667
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4f3c00c4cc00000c003c00c3c
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0ce30fff0200f433df00bcc2
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 23076780667
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f7c0203f80310000c0030f00f1
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 23079980667
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f43f1f0c40f100f4cfc3ff3c000000c0030f0031
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfefffbffdf0083fd33f7cfd3ff7c3e
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 23083180667
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc0230f80fe00c40f10000c0030f003d
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 23086380667
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f7c0203f80310000c0030f00f1
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 23092780667
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c3cf003133003c00000c003c00fc0
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fff080fe30fff0200f433df00bcc2
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 23095980667
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00c40f10fc4cfc0000c0030f0ffc
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffcfefffbc3e0ff4ffdf0080fe
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 24705580667
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3c00c4f000000c000c00c3c
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfffc2f00bf02f3083c3
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 24769580667
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c43313300fc00000c003c00c3c
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0cc3f3cffcc20cf7c02fc0bfc2
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 24833580667
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200c40f100f4c3c0000c003c00f3c
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0cc3f3cfffc20c0bf02f308003
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 25345580667
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c3cf003133003c00000c003c00fc0
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f330fcf3ffc0bcc200f433df00bfc2
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 25473580667
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0200c40f100f4c3c0000c003c00f3c
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fccc3f3cfffc2030bcc20f08333
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 2574700667
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2bb5e5632a000048900000019e5400000cf281cc722bb62f00000002281000176bca040028aed8bc8cb6000a2f000280068bcdc560000400000000010095120000400b158000100000a0000c20b1c8aed8bc
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcc64000a97e39880579362c64000a97c058800059acc642bb5fb65b8800058a0162015e4db319004fdd18e6376bf324b19004fdd18cb6015db140588002bad96e2000aeb400280576c5016376bf324b190aed7ed
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2416455985061) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5715da00180010000), (unpackWindows 11 3 5 0x1196f31c96398ca998c8b194b718e6202c40028000), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2416455985061) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 3854700667
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15e000aa94000000669500002aada5400000cd2817c320009f500000002281000155b4a04afb8aab7b4000a0019ed00028aab7b48492000040000000001002bd200004032f48000100000a0000c22efb8aab7b4
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbbe0000a55df77805582e2be0000a55c057800049a865e0001229f09000048a015e01560b8af80aab6e52be00157326ef80055cc9015f55b6f05f090002aa5000a01556f5f0c80555bd7ddf55b6f06ef80aab6e5
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2308410714789) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x55155600180010000), (unpackWindows 11 3 5 0xf866efb95f77c2577c0af8432f7dde02bc0028000), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2308410714789) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 8974700667
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003cf0323c33830fd000f4f03d00ff400f1000c4f0310c0f000000c003f0000cff00ff1
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 10254700667
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00f3c0c8f0ce0c3f4003d3c0f403fd003c433fc000c7f0000000030000c0f00ff1
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 21774700667
noncomputable def c572tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd5b4a04000000228100000334a04afb8aabccc2beeb6af332f9badabcccbe6e2aaf330afb8002ccc000ab6aded00028aab7b4000a0000c2000000001002bd20000402f948000100000a0019ed2f9b8002ccc
noncomputable def c572tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x337cb573bc1015ed5cef05f7cb573bc17df2014ef0400280555bd015e014ef0737c8053bc1000ad5b56f5f7c8002aa5cdf2000aa940000aab69500000019a540002dab695015e000aa94002d56d5bd
noncomputable def c572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89576065) c572tll c572tlr
noncomputable def c572trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcdf2000122af9b80555e57df2000122af9bd56d5e5be6ed5b5794afbd56d5e52bee015579737c8aab6dd015e2aadb75f7c8aab6dd7df2b6adb75f7cd573bc1cdf355cef04057adab6ddcdf2b6adb74afbb56d5e5
noncomputable def c572trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f9800029d7be602aae6dcaf800029d7be60b6ae6df37c805582e2be0b6ae6dcaf80aab9b7015e01560b9f7cd56d82ecdf355b60bb37cb56d82e015ed5b60b9f7cb56d82e015f55b60b9f7c805582e
noncomputable def c572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23488103578) c572trl c572trr
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23577705409) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xab55b5ab68aab5b5600180010000), (unpackWindows 7 3 5 0x19be5f7cdf372bee02bc0028000), c572t⟩
theorem c572tll_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tll.values = true := by
  decide +kernel
theorem c572tlr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tlr.values = true := by
  decide +kernel
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89576065) c572tll c572tlr (by decide +kernel) c572tll_closed c572tlr_closed
theorem c572trl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572trl.values = true := by
  decide +kernel
theorem c572trr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572trr.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23488103578) c572trl c572trr (by decide +kernel) c572trl_closed c572trr_closed
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23577705409) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 23054700667
noncomputable def c573tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xafbaeabcccbe6ebaaf330afb8aabccc2bee000b332f9b8002cccbe6e2aaf33000280067b4000a2aaded2f94800010000000000400af48000100000a0000c20002aeab7b4
noncomputable def c573tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f7c8aabaddcdf22aaeb74002d5755bdcdf2000aa9400280555bd015e2aaeb740002eab695015e000aa94000000669500000334a04000556d28100002aada55f7c8002aa5
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c573tll c573tlr
noncomputable def c573trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x337c805582e015f55d60b8057805582ecdf20001228057800049a7df201560b8afbd5755e5be6f55d5794afb80555e57df2baaeb7737caeabaddbe6e0155795f7c800048a
noncomputable def c573trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaf82eab9d7be60baae75caf80aab9d72be0000a75ef9800029d7be602aae75c057d573bc27df355cef09f7c8053bc2cdf355d60b80578053bc2cdf2014ef0b37cd573bc2
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163813603374) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23537040093) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x155d402aaeab155600180010000), (unpackWindows 7 3 5 0x19be5f7cdf372bee02bc0028000), c573t⟩
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tll.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlr.values = true := by
  decide +kernel
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trl.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trr.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163813603374) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23537040093) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 2606700667
noncomputable def c574tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22810000033ca0635e8b2d8cc000a2cb62f0002bf6d8bc8d7afdb633000280003088d7a000a2f0b15800010000000000402b648000100ec56000040000280068bc
noncomputable def c574tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x235e80596c5000ad7edb1635b3f6d9bdaf62000b2b635b0b2d9bd000a0165b140003f6d7958d6c0009e9400000067950001b6bca0635b000048900002cb5e540588002cad
noncomputable def c574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106623617) c574tll c574tlr
noncomputable def c574trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b1a8b2d7f52c6afdb5fd7b1aedb3ed9ec6b96cfb64b1aedb3ed92c6a2cb5fd4b1a804fed9ec6a013fb64058edafdd5016396bf756bd8e5afdd5af63b6bf754b1ae5b3ed9
noncomputable def c574trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c6bb6bedbfb1aedafb6fec6a000ad9cb1ae5afb6fec6b96bedbc058b5fbab6af62d7eead80588059ab6af620001628058800059aaf620166ad8b1a8002b67
noncomputable def c574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4061629175797) c574trl c574trr
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2430605440709) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x35fb00b3b6bf2d7bf6d165a00180010000), (unpackWindows 8 3 5 0x8d7b1adbb1a9635af6202c40028000), c574t⟩
theorem c574tll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tll.values = true := by
  decide +kernel
theorem c574tlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlr.values = true := by
  decide +kernel
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106623617) c574tll c574tlr (by decide +kernel) c574tll_closed c574tlr_closed
theorem c574trl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trl.values = true := by
  decide +kernel
theorem c574trr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trr.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4061629175797) c574trl c574trr (by decide +kernel) c574trl_closed c574trr_closed
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 2) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2430605440709) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 7726700667
noncomputable def c575tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x500aab7b4000af00052bc400005000067b4000053556b7b4000055d56b7b400005000003082bef9000003080000000000100015e900000100be5e900000100cbef900000308
noncomputable def c575tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xcbef93556b7d42bef9000067d4cbef9000067d42bef93556b7d47df2f5aeb2bc4000afaaeb2bc4000af01ab2bc47df2f01ab2bc4000af5aeb2bc47df2faaeb2bc4
noncomputable def c575tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2215717793770436) c575tlll c575tllr
noncomputable def c575tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x5d56b695000001556d2810000000006695000003556b695000000000228100000000cd281cbef95d56b7d42bef900aab7d4cbef900aab7d400000aad6d281
noncomputable def c575tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2bef9aaeab5bd2bef95aeab5bdcbef95aeab5bd00005aaeab5bd2bef901aab5bdcbef901aab5bd000af00002aa57df2f00002aa50000501aab5bd000055aeab5bd
noncomputable def c575tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 11187861) c575tlrl c575tlrr
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 772928175519700) c575tll c575tlr
noncomputable def c575trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x15f700006ae57df2faad755dd000af155755dd7df2f155755dd000af000d55dd7df2f000d55dd00005000555bd2bef9000555bdcbef9000555bd000afaad755dd
noncomputable def c575trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x7df2f01aab8ae000af0000049a7df2f0000049a000af01aab8aebe5f75d56bae5015f700aabae5015f73556bae5be5f73556bae5015f75d56bae5be5f700aabae5
noncomputable def c575trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3349073763527397) c575trll c575trlr
noncomputable def c575trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x15f7aad75ccabe5f700002cca015f7000d5ccabe5f7000d5cca000af000558ae7df2f000558ae7df2f5aeab8ae000afaaeab8ae7df2faaeab8ae015f700002cca
noncomputable def c575trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xbe5f100002957015f11557592fbe5f11557592f015f100002957be5f1000d592f015f1aad7592f015f715575ccabe5f715575cca015f1000d592fbe5f1aad7592f
noncomputable def c575trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3349076629740746) c575trrl c575trrr
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 753144608942) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3587679244170685) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 5 0x15575aad75000d500055aaeab5aeab01aab00aab5d56b3556b000060000200000), (unpackWindows 8 4 5 0xcbef92bef9be5f7015f77df2f000af0000500000), c575t⟩
theorem c575tlll_closed : every (GhostNGram.checkLocal c575M c575S 3) c575tlll.values = true := by
  decide +kernel
theorem c575tllr_closed : every (GhostNGram.checkLocal c575M c575S 3) c575tllr.values = true := by
  decide +kernel
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 3) c575tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2215717793770436) c575tlll c575tllr (by decide +kernel) c575tlll_closed c575tllr_closed
theorem c575tlrl_closed : every (GhostNGram.checkLocal c575M c575S 3) c575tlrl.values = true := by
  decide +kernel
theorem c575tlrr_closed : every (GhostNGram.checkLocal c575M c575S 3) c575tlrr.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 3) c575tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 11187861) c575tlrl c575tlrr (by decide +kernel) c575tlrl_closed c575tlrr_closed
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 3) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 772928175519700) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trll_closed : every (GhostNGram.checkLocal c575M c575S 3) c575trll.values = true := by
  decide +kernel
theorem c575trlr_closed : every (GhostNGram.checkLocal c575M c575S 3) c575trlr.values = true := by
  decide +kernel
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 3) c575trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3349073763527397) c575trll c575trlr (by decide +kernel) c575trll_closed c575trlr_closed
theorem c575trrl_closed : every (GhostNGram.checkLocal c575M c575S 3) c575trrl.values = true := by
  decide +kernel
theorem c575trrr_closed : every (GhostNGram.checkLocal c575M c575S 3) c575trrr.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 3) c575trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3349076629740746) c575trrl c575trrr (by decide +kernel) c575trrl_closed c575trrr_closed
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 3) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 753144608942) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 3) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3587679244170685) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 9006700667
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f00f3c0c8f0fe0c3f4003d3c0f403fd003c433fc000c7f0000000030000c0f00ff1
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 14126700667
noncomputable def c577tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x228100000334a05f198aab7e4000b9baded1f1980067e47c679badf91f198000308000a0019ed26f4800010000000000400af48000100000a0000c200028aab7b4
noncomputable def c577tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f19af375bd015e0366f15f199b375bd7c6601556f40029b375bd000abcdd6f40578002aa58cde000aa940000aab695000175b4a04000000669500019bada5400280555bd
noncomputable def c577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89576065) c577tll c577tlr
noncomputable def c577trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2337800049a015e01562ba6f8e6ebccd9be22aaf334af8e6ebccd015e0001268af88006ccd9be2001b334057dd79bc5015f55e6f16337d579bc58cdf75e6f14af88aabccd
noncomputable def c577trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2be375e677e6f8dd799df9be2036677caf8d5799df9be355e677caf880029d79be2000a75c057af378ae015e6cde2ba3379b378ae8cdebcde2b8af880d99df
noncomputable def c577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420080203950) c577trl c577trr
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420080745413) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x175e6abc80d95e6e6cdc02ae6eb155600180010000), (unpackWindows 7 3 5 0xf8ce6f895f18cde02bc0028000), c577t⟩
theorem c577tll_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tll.values = true := by
  decide +kernel
theorem c577tlr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tlr.values = true := by
  decide +kernel
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89576065) c577tll c577tlr (by decide +kernel) c577tll_closed c577tlr_closed
theorem c577trl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577trl.values = true := by
  decide +kernel
theorem c577trr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577trr.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420080203950) c577trl c577trr (by decide +kernel) c577trl_closed c577trr_closed
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420080745413) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 15406700667
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3f430fd3c3f4f03d03fc4003dfc0f7f0310fff000310c0f000000c003f0000cff000f1
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fffffc3fff3ff3fff8f0fe3cffbf03fffff43ffd3fff7f3fd0cff4f3fd03ff4f032
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 16686700667
noncomputable def c579tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x175b4a04000000669500000008a0400000cd281000155b4a0400280067b4000a2aaded2334800010000000000400af48000100000a0000c20002e6eb7b4
noncomputable def c579tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15f9be6f15f19e6f9bc5015e2ae6f15f198ab9bc59c662ae6f1400280555bd000b5cdd6f5f198002aa500019bada540578002aa59c66000aa94002df375bd
noncomputable def c579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 11187861) c579tll c579tlr
noncomputable def c579trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15f5cde2b8057df378ae9c660001228057800049a015e01562b8af8df37ccd8ce37cdf334af8d737ccd2be201573363388055ccd8ce35cdf335f19800048a
noncomputable def c579trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaf8e6f99df8ce39be677e33880029d72be22ae677e3388ab99df7c677cde39a719df378e69c660156399f19d7378e69c675cde398af880029d7
noncomputable def c579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2137149233382) c579trl c579trr
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2687012674501) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x337c8ab9be6f5cdc02ae6eb155600180010000), (unpackWindows 7 3 5 0x138cdf19c6712be202bc0028000), c579t⟩
theorem c579tll_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tll.values = true := by
  decide +kernel
theorem c579tlr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tlr.values = true := by
  decide +kernel
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 11187861) c579tll c579tlr (by decide +kernel) c579tll_closed c579tlr_closed
theorem c579trl_closed : every (GhostNGram.checkLocal c579M c579S 2) c579trl.values = true := by
  decide +kernel
theorem c579trr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579trr.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2137149233382) c579trl c579trr (by decide +kernel) c579trl_closed c579trr_closed
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 2) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2687012674501) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 21806700667
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fd3c3f4003d003c40ff13c0f433fc0fff3f0000000030000c0f00031
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3ffffffff03f3cff8fffefc3fcfffd3c0c80ffd0cff4f3fd0fff4f0fe
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 23086700667
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f3c0c8f0fe0c3f4003d3c0f403fd003c433fc000c7f0000000030000c0f00ff1
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 2) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 2574860667
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7cb60009f10afcb6eb7b4cbf2dbaded000280067b400000000401e928000100000a0000c20002b6eb7b4
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdbada576f4800269500000019a540005d6d281dbd20000a04000000228100000334a04af48002695
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752827236993) c582tll c582tlr
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcbe4013697df9789b792e2be4013697c057800049acbe4dbadbb65b7800048a015e26de4bb2f90051dd17e5f75b7324af90051dd17cb626dd6f65b7804dba57ca8000a2d400289b75bd015f75b7324af936eb6ed
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23488420773) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x4db804d6dd600180010000), (unpackWindows 12 3 5 0x7cb797e4afce5f22be52dbdf9780afdbd257a40028000), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752827236993) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23488420773) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 8974860667
noncomputable def c583tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xafbb718c48000adaaded0afb804dc482bee26e312000280067b400000000401e928000100000a0000c20002e1ab7b4
noncomputable def c583tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x186ada54af4800269500000019a54000356d2812bd20000a04000000228100000334a04000556d281
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754810195016) c583tll c583tlr
noncomputable def c583trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x57b7186dd015edc4af04057e312bc1015e26e1b7400289b55bd015e0136a94002b70d5bd000b8c356f405789b2bc1
noncomputable def c583trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2be0013655caf837189372be18c624dc05789b582e015e0001268057b70d82e015f8c360b8af809b8937
noncomputable def c583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23592011485) c583trl c583trr
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57325205) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc630dc604dc09b5c61adc34026b6abc35600180010000), (unpackWindows 4 3 5 0x15e57a40028000), c583t⟩
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tll.values = true := by
  decide +kernel
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlr.values = true := by
  decide +kernel
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754810195016) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583trl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trl.values = true := by
  decide +kernel
theorem c583trr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trr.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23592011485) c583trl c583trr (by decide +kernel) c583trl_closed c583trr_closed
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57325205) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part047
