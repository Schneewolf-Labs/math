import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c485M : Machine 4 := unpackMachine4 583517537
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf100ff4c031330c4cf31300f0cc3c000c030f00f3c0cf3c
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c00030300c0f03cff08300ecf00b3f02ccf083c0e
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 711517537
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c400f103ff03ffc3fff0f0fc0cff00ff0000c030f0300f0f3fc
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc33ce0ff3833f333ff73002303f403fd30ff4300e
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 1031517537
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300c400f103fc4c03c000c030f003fc00ffc
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30ff3833f303fcc300e30ff4cffdcc00833ce
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 2) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 1095517537
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd03fc4c0fd00ff4c031000c030f0300f000f1
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc33ce33ff730020c0383fce
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 1159517537
noncomputable def c489tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c403f1300c40f3c33cf000f1cf3c00cf00f3c030f0000c00f30cc3c0c03c
noncomputable def c489tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff70ffdc0ff4ccfd00ff4c3fd033f700fd303f4cf3d33fc4c03d003f70cfd
noncomputable def c489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c489tll c489tlr
noncomputable def c489trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf380fce00f383ccecf338c3ce0c338300e0fc383fc2cc0080fc2cff0b30ce
noncomputable def c489trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcc0ff30cfcf33f333fcf3cf300fcf30f3cff3830f30f3ccc3f3
noncomputable def c489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c489trl c489trr
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c489t⟩
theorem c489tll_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tll.values = true := by
  decide +kernel
theorem c489tlr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlr.values = true := by
  decide +kernel
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c489tll c489tlr (by decide +kernel) c489tll_closed c489tlr_closed
theorem c489trl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trl.values = true := by
  decide +kernel
theorem c489trr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trr.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c489trl c489trr (by decide +kernel) c489trl_closed c489trr_closed
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 1223517537
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ff730020c038c031000c030f0300f000f1
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 7365557
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef038cf1f3c4c02c0c40f100c003cc0f30f1
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 7365577
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c400f1303c40cf100cf0c33c000c00330300f0c031
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330e0c03b300e0cc383cc20c30b30c20330b3cc2
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 71365597
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3330cc0230380c3c0c40f100c003cc0f30f1
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 135373597
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330cc0ec034c02030c0f1c3c703c00c003cc0c400d
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 135381597
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3303b00d30080c3c3c703103c703c00c003c00c400d
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 135389597
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c703c00c303000f3031
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330cc0ec034002300bc0e
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 135397597
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c3303b00d3008003c3c703103c703c00c003c00c400d
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 135413597
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4ccf1300c400f1303c43330cccc33030000c0303000cc0c03c
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c3cc30f300e0cc3b330e33337300200334c0cd03334300e
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 135429597
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30c30f30020000830020c03800f100034c03c000c0003c300c4c00d
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 135437597
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340f1c3c403100c003cc0f3031
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30f0033008c0e000cc03
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 135469597
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330cc0ec0f4c02030c0f1c3c703c00c003cc0c403d
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 135477597
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3300cc0230380c300f40f1c3c703c00c003cc0c703d
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 135493597
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f4c031003c40ff103fc03ff0000c030f00cfc0c03c
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c30c03833ce0ff38cffd00ff4c3fd03ff73002
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 2) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 135501597
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c703100c003cc0f00f1
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330fc0ec0f4c0230380c3
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 135509597
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cf73002300f40cf1333c4033d003c4c33c300c4c03c000c0033000cf0c0f1
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30f30c3ccc3830c30330c300ecc0383cc2cc3080cc2cf308330e
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 135517597
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330cc0ec0f4c02030c0f1c3c703c00c003cc0c403d
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 199365597
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3303800ec0380c3c3c703103c703c00c003c00c4c02
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 2823365597
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00fc30cc0e030ccc3c3c703103c703c00c003c00c4c02
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 4103365597
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c703c00c303000f3031
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f330fcc3003c0c33008c0ef03b0c3
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 9223365597
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30080f1c3c733130c43313cc4031ccf0f3c30f003000f303c0cf3031
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfcc3c0cfc03ccc3003c30f030cc0e3c38cc23c0bf02f30b0c3
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 10503365597
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3003c00c3cc008300e0c30c00f100008c03c000c0003c300c43002
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 22023365597
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c703100c003cc0f00f1
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcc300ff0c3303bc0e030ccc3
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 23303365597
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3080cc2cc0080cf1333c430c2003c4c33c300c4c03c000c0033000cf0c0f1
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cff3cc30330c3cc3300ff330e0c30f300ecf308300e0cc3b30c3
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 2) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 391365597
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c400f1303c40cf100cf0c33c000c00330300f0c031
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3cc30c0cc30f30f330e0c03b300e0cc3830c3
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 2) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 455373597
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc400f1303c403f1c03c0c03c000c30030003c0c031
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c30c33b30ce0c30c300e00c34c30dcc00b300e
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 455381597
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30f30020c03800f1000c0c03c300c4030d
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 2) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 455389597
noncomputable def c517tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1f00f3f330300f0c031cccc3c3300ccc30330000c0033030cc0f330
noncomputable def c517tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c34330dc0c37fcf100c34c30dcf3c7ccf10f3c70cf1f03c40cf1333c4fcf1
noncomputable def c517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c517tll c517tlr
noncomputable def c517trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0308c0c2cc008fccdff33400c20f334cccdf33340ccd3cc37f30dc33373ccd
noncomputable def c517trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c30ff0c30c30cf30efcc3b30c30cc38c30ef0c38030e0c03b300ec0c3b330e
noncomputable def c517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c517trl c517trr
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c517t⟩
theorem c517tll_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tll.values = true := by
  decide +kernel
theorem c517tlr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tlr.values = true := by
  decide +kernel
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c517tll c517tlr (by decide +kernel) c517tll_closed c517tlr_closed
theorem c517trl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517trl.values = true := by
  decide +kernel
theorem c517trr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517trr.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c517trl c517trr (by decide +kernel) c517trl_closed c517trr_closed
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 2) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 455397597
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c0cc30c03830c20f30800c300c340331003c4033c000c0c03c300c73002
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 2) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 455413597
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1300c4cc3130cc4cc3c000c00c30300f0c33c
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30c0383c0e0c30f30c2cc00b3c02ccc0b3cc2
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 455421597
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf100c340331030c4cc3130cc4033c30cf00c3c000c0c03c330f0c031
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc30f30c00c30c0383c0e0c30f30c20f30b3302cf00833020c30b3cc2
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 455429597
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d330c4c331003c4c33c000c0c03c330f0c031
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30c0383c0e0c30f30c20300b3c02ccc0b3cc2
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 2) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 455437597
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc34300230cc4cc3100cc400f1000c4033c30cf0c03c000c0003c330f0c031
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c3cc30030c3c0e0300c30c3cf30b30c20f30b33020f00b3c020c308300e
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 2) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 455461597
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf430f13c3c7f0f1300c7c031000c0c03cf00f000f1
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c3fc03830c33c30c300e3ccf7f33dcc008f00e
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 2) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 455469597
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c30330c3cc2cc00830c20c0380331003c4033c000c0c03c300c4033d
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 2) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 455477597
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30f30020c03800f1000c0c03c300c4033d
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 2) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 455493597
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f4033d00fc4c031003c40ff10ffc033f003fc00cf0000c030f00f3c0c03c
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fce0c30c3cce0c03830ce0cf380ffd33ff403fd303f4ccfd30ff73002
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 455501597
noncomputable def c527tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c4c0f1f03c430f1300c7c031000c0c03cf00f000f1
noncomputable def c527tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc4fcf1ff3c403f1f33c43cf1fc3c40cf1333c73cf1
noncomputable def c527tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c527tlll c527tllr
noncomputable def c527tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf7fff1300f7c03d0ffc73ff13cfc7f3f103fc4fff1
noncomputable def c527tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33f7c0fd033f4ccfd3ccf7f33df0cf4333dcccf4c0fd
noncomputable def c527tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c527tlrl c527tlrr
noncomputable def c527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c527tll c527tlr
noncomputable def c527trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff433fdccff4f3fd00ff4c3fdcf3f4fcfdff3f7c3fd
noncomputable def c527trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03b30020c03b300ecfff4fffd33ff7cffd0fff7fffd
noncomputable def c527trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c527trll c527trlr
noncomputable def c527trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff33bf0ce0f338fccefcc3830ce0cc3b330e3cc38f0ce
noncomputable def c527trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c30c30f30c33c30cffce3cf3bf3ce0ff3bffce
noncomputable def c527trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c527trrl c527trrr
noncomputable def c527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c527trl c527trr
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c527t⟩
theorem c527tlll_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlll.values = true := by
  decide +kernel
theorem c527tllr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tllr.values = true := by
  decide +kernel
theorem c527tll_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c527tlll c527tllr (by decide +kernel) c527tlll_closed c527tllr_closed
theorem c527tlrl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlrl.values = true := by
  decide +kernel
theorem c527tlrr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlrr.values = true := by
  decide +kernel
theorem c527tlr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c527tlrl c527tlrr (by decide +kernel) c527tlrl_closed c527tlrr_closed
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c527tll c527tlr (by decide +kernel) c527tll_closed c527tlr_closed
theorem c527trll_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trll.values = true := by
  decide +kernel
theorem c527trlr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trlr.values = true := by
  decide +kernel
theorem c527trl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c527trll c527trlr (by decide +kernel) c527trll_closed c527trlr_closed
theorem c527trrl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trrl.values = true := by
  decide +kernel
theorem c527trrr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trrr.values = true := by
  decide +kernel
theorem c527trr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c527trrl c527trrr (by decide +kernel) c527trrl_closed c527trrr_closed
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c527trl c527trr (by decide +kernel) c527trl_closed c527trr_closed
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 455509597
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d30cf40cf1003c4c0f1333c4c33c300c4c03c000c0033000cf00331
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30f30c3ccc3830c30330c300ecc0383cc20c3080cc2cf308330e
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 455517597
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c30330c3cc2cc00830c20c0380331003c4033c000c0c03c300c4033d
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 2) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 519365597
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30c300e00c3800f1000c0c03c300c73002
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 3143365597
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c08cc2c3c733103c4c02c0c733c00c703c00c003c0cf0331
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f30f003f0c3330f00f3c0c303cc0f0033c38003300c0c3
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 4423365597
noncomputable def c532tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32819cd066db2e111500066c401500000a0405419b6cb8000000006000540006694000066db2e0b3419b6cb8
noncomputable def c532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9cd0033636405400cd8d92cd00336364b39b6d99a144540002264002b6d99a10166db66686739b6d99a1
noncomputable def c532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57512577) c532tll c532tlr
noncomputable def c532trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5999b64662a1c0336d4a68700cdb52000a66d919a68880065368aa20000c08002800040e2a2200194d800700cdb52
noncomputable def c532trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9cd066d1d1c05419b47472cd066d1d1ca8880cda2b9ce666d919800019b4717000a033688e68880cda2b
noncomputable def c532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771376243814) c532trl c532trr
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722225595138) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x336c03340030000), (unpackWindows 11 3 5 0x139ccb3980b39a2254451154e682cd002a00028000), c532t⟩
theorem c532tll_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tll.values = true := by
  decide +kernel
theorem c532tlr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tlr.values = true := by
  decide +kernel
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57512577) c532tll c532tlr (by decide +kernel) c532tll_closed c532tlr_closed
theorem c532trl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trl.values = true := by
  decide +kernel
theorem c532trr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trr.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771376243814) c532trl c532trr (by decide +kernel) c532trl_closed c532trr_closed
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722225595138) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 8263365597
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1300c4cc3130cc4cc3c000c00c30300f0c33c
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0f03830c30f30f3cc2cf00b3302cc308300e
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 2) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 9543365597
noncomputable def c534tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031ccf0f3c00c4c3c00c003cc0f033c
noncomputable def c534tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f02300bc023c080f10cc73313cc70f1
noncomputable def c534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c534tll c534tlr
noncomputable def c534trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c003f308c0e3c3b003
noncomputable def c534trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f30f033f00fc30ccc3003c30f
noncomputable def c534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c534trl c534trr
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c534t⟩
theorem c534tll_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tll.values = true := by
  decide +kernel
theorem c534tlr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tlr.values = true := by
  decide +kernel
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c534tll c534tlr (by decide +kernel) c534tll_closed c534tlr_closed
theorem c534trl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534trl.values = true := by
  decide +kernel
theorem c534trr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534trr.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c534trl c534trr (by decide +kernel) c534trl_closed c534trr_closed
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 10823365597
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33002330c4c331003c4c33c000c0c03c330f0c031
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0f03830c30f30f3cc2cf00b3302cc308300e
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 2) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 15943365597
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00830f13c3c7f0f1300c7c031000c0c03cf00f000f1
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f00cfc333f3ccfcf0c33c03bf00e0c30ff0c3
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 2) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 17223365597
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc23038c0203c70f13c0b33cc0c703c00c003c0cf3331
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03fc30ccc3c0ff3033c0cc03000f0030c0c0c3
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 22343365597
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa8280003022ce6da3e786739b68f9e1000ada3e784b3c00cdbd19cf00336f44059b68f9e1c5d4000226400000032810000da3ca0717500066c400000000600054000669401500000a0405c00cdbd1
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2cf066d1f7e73c19b47df9e2e03368ac00280cda232e2e03368ac05c19b47df9ce666d30f805999b4c3e2ce666d30fa78b8006536000a0001038b8b8006536000a66d30f800019b4797
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206327304962) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x336803340030000), (unpackWindows 12 3 5 0x9cf059e005c4f172e2f39ccb3980b3c5d402a00028000), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206327304962) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 23623365597
noncomputable def c539tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33130cf0c031330c4cc3c000c00330300f0033c
noncomputable def c539tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330b3302cc30b3002303c40cf1333c73c02
noncomputable def c539tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c539tll c539tlr
noncomputable def c539trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc330eccc383c0ecf308300ecc03b3c0e
noncomputable def c539trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cff3cc300cfc0cc300c0c30c3cc30c3cc3
noncomputable def c539tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3075) c539trl c539trr
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c539t⟩
theorem c539tll_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tll.values = true := by
  decide +kernel
theorem c539tlr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tlr.values = true := by
  decide +kernel
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c539tll c539tlr (by decide +kernel) c539tll_closed c539tlr_closed
theorem c539trl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trl.values = true := by
  decide +kernel
theorem c539trr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trr.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3075) c539trl c539trr (by decide +kernel) c539trl_closed c539trr_closed
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 2) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 8391365597
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c73002303c4c031003c40cf10ccf0033c30cf0c03c000c003303c0f0f33c
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccfcf33f30cfcf3cc30cf0333f30f3033cf330ecc038330e0c3cc3cf3
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 10951365597
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c300e00c3830f3300c400f1000c0c03c3c0f33002
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 2) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 775373597
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c703c00c303000f3031
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cfc0ef034c0230380f3
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 775381597
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccc02303b0f330340f1c3c703c00c003cc0c7c0d
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 775389597
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0340cd03c70f1303703c00c7c3000c0c3000f3031
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc0e03cf0f3300800e3337ccdc00b00e
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 775421597
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc30f3cc008f00d0c008300e00034c031003c4c03c000c0003c000c4300d
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 2) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 775429597
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc0f3c3cf00e300800e3038c0d03c70f100c403000f303cc0c7c0d
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 775501597
noncomputable def c547tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c703100c003cc0f00f1
noncomputable def c547tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7c3d03f703dcfc4ff1ffc4c3d
noncomputable def c547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c547tll c547tlr
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0f333cffcef338fce03cfc0e3008c0e3ff7cfd0ff73fdfff4cce
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c547t⟩
theorem c547tll_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tll.values = true := by
  decide +kernel
theorem c547tlr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tlr.values = true := by
  decide +kernel
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c547tll c547tlr (by decide +kernel) c547tll_closed c547tlr_closed
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 775509597
noncomputable def c548tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1300c400f1303c4033c000c00330300f0c33c
noncomputable def c548tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc308f33dcc008c33d300f4f03d00cf4333d
noncomputable def c548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c548tll c548tlr
noncomputable def c548trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc338330eccc38300e033083cc2cf30b300e
noncomputable def c548trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cc0cf30f3cc30f3033383ccecf33b30f3
noncomputable def c548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c548trl c548trr
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c548t⟩
theorem c548tll_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tll.values = true := by
  decide +kernel
theorem c548tlr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlr.values = true := by
  decide +kernel
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c548tll c548tlr (by decide +kernel) c548tll_closed c548tlr_closed
theorem c548trl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trl.values = true := by
  decide +kernel
theorem c548trr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trr.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c548trl c548trr (by decide +kernel) c548trl_closed c548trr_closed
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 839365597
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3303bc0ec3cc0f1c3c703c00c003cc0c4c02
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 3463365597
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f33cc0f3c3cfcf330080f1c3c703c00c003cc0c4c0e
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 11143365597
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3303c0f3c038c0ec3ccc0203c70f100c403000f303cc0c400e
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 1031373597
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031003c40ffc00ff303fcc3ff3003c300f00ff0000c033f00ffc300fc
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff333fcc30f30ff38c0f330fcf30020c0380fcd30334c3cd33f3433ce
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 1031381597
noncomputable def c553tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x671867d63c00550000281ce5467d63c0b9519f58f09e5467d63c15c619f58f0015467d63c15c600067dc67180019f700550006794000000006000006de9180000067ede5393519f58f0
noncomputable def c553tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x339cbeb1ca92ab8fac66c4b9cbeb1ca90172fac72a793cbeb1ca99e72fac72a4002beb1ca95726fac72a59c60000b990000f48ca055c60000b990154fdbf8959c9beb1ca9
noncomputable def c553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c553tll c553tlr
noncomputable def c553trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe32e0000c08002800050e5718033f9b679500cfe55ce54033f954aa28000302e4d4033f9578ce000663d2ab867ed8f66ae000663dcab8fac66c78ce3eb19b1cab800198f4b9500cfe55
noncomputable def c553trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32ae00cfab3e338033eaccaae00cfab30000fdbd20c00280cfdab9ab8033eaccb9c99f55469e7267d551805c99f5546572667d55199c999f5546e4f267d551b39c99f5546
noncomputable def c553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 786339086) c553trl c553trr
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2658113624497) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x67eccfabf6f019fb7a40030000), (unpackWindows 20 3 5 0xe33995726ae155cce733ce4b9cf2790172ce4d5c9b38c57199caa795172ae4d402a80028000), c553t⟩
theorem c553tll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tll.values = true := by
  decide +kernel
theorem c553tlr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlr.values = true := by
  decide +kernel
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c553tll c553tlr (by decide +kernel) c553tll_closed c553tlr_closed
theorem c553trl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trl.values = true := by
  decide +kernel
theorem c553trr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trr.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 786339086) c553trl c553trr (by decide +kernel) c553trl_closed c553trr_closed
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2658113624497) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 1031389597
noncomputable def c554tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x561867de38198619f78e02d5467de382b5519f78e0c55467de38158600067cc66180019f300550006794000000006000005de9180000067dde5005519f78e0
noncomputable def c554tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x562afbc6aa598abef1aa92d6afbc6aa6b5abef1aa9c56afbc6aa40553eefc25000afbc6aa558600009990000000ca040003d232816618000266405abef1aa9
noncomputable def c554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c554tll c554tlr
noncomputable def c554trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaab000198fb0cc000663ec3260000c08002800050e000b77a543b15500cfc5d5618033f174b5500cfc5daab0fbc6ac70cc3ef1ab1ad54033f174aa28000302
noncomputable def c554trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2aac00cfbb3c330033eecc0003eef483000a033eeacaac00cfbb3c56a67dd51958a99f7546016a67dd518b5a99f7546ad6a67dd51998a99f7546
noncomputable def c554tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733392893502) c554trl c554trr
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733431667377) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xcfbbeef019f77a40030000), (unpackWindows 17 3 5 0x6198aab0556198aab15c56b5ad4b5a80b56618ac3315556aa2d5402a80028000), c554t⟩
theorem c554tll_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tll.values = true := by
  decide +kernel
theorem c554tlr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tlr.values = true := by
  decide +kernel
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c554tll c554tlr (by decide +kernel) c554tll_closed c554tlr_closed
theorem c554trl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554trl.values = true := by
  decide +kernel
theorem c554trr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554trr.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733392893502) c554trl c554trr (by decide +kernel) c554trl_closed c554trr_closed
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733431667377) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 1031413597
noncomputable def c555tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc003300ccc03c30000c03030cc0c33c30
noncomputable def c555tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff0cf3c00ff0cc3ccfcc00ff0300f0c33c
noncomputable def c555tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c555tlll c555tllr
noncomputable def c555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c34cc0d30c34cff130fc40ff1300340cf1003c4c0f130cc4cffc300c4cc3133cc4ccf1
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c555tll c555tlr
noncomputable def c555trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0b3002cf008c3cd303340ccd33334cfcd
noncomputable def c555trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf03b300e0f03b3fc2cc30b3cc2ccf08300e
noncomputable def c555trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c555trll c555trlr
noncomputable def c555trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffcc0ff30ffcc3cf30c3cf30f3cf3cc3fce0cf3b33cecc33b330e0fc3b3f0ecf33b3fce
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c555t⟩
theorem c555tlll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlll.values = true := by
  decide +kernel
theorem c555tllr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tllr.values = true := by
  decide +kernel
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c555tlll c555tllr (by decide +kernel) c555tlll_closed c555tllr_closed
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlr.values = true := by
  decide +kernel
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trll.values = true := by
  decide +kernel
theorem c555trlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trlr.values = true := by
  decide +kernel
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c555trll c555trlr (by decide +kernel) c555trll_closed c555trlr_closed
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trr.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 1031429597
noncomputable def c556tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc330f0c33c33cf0c03c000c003f003fc00c3c
noncomputable def c556tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34c0cd3333400f1330c4c33133cc40ff1
noncomputable def c556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c556tll c556tlr
noncomputable def c556trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c2cfc0b30c2cf30b3302cc00b3c020cc083f02
noncomputable def c556trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc30f30f3cc3fce0c0383c0e0cf3800f3
noncomputable def c556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212930) c556trl c556trr
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c556t⟩
theorem c556tll_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tll.values = true := by
  decide +kernel
theorem c556tlr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tlr.values = true := by
  decide +kernel
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c556tll c556tlr (by decide +kernel) c556tll_closed c556tlr_closed
theorem c556trl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trl.values = true := by
  decide +kernel
theorem c556trr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trr.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212930) c556trl c556trr (by decide +kernel) c556trl_closed c556trr_closed
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 1031437597
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333400f103fc4c0cd033f003fc000c00ff0300f0c031
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3f330c3cc03f30cf383fce33f3730020c0383333
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 1031469597
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd30ff40ff1300c400f1300f4c3fc03ff0c03c000c00ff000ff0cffc
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcf30f3cff3830f303fcc33ceccf3b300ecc008300ecc3383fce
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 2) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 1031493597
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff100ff0c031003c43ff0000c033f003fc0c03c
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30cf383fce0c3cf300230ff40ffd33ff4300e
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 2) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 1031509597
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd333f4c031003c40ff1300f00f3c000c003f003fc003fc
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3fce0c3cc0cf30ff08300e33ff730020cf0833ce
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 2) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 1031517597
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300c400f103fc403fc000c00ff0300f00ffc
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30c3cc33f303fcc33ce33ff730020c0383fce
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 2) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 1095373597
noncomputable def c562tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c43fccff00fc00c003cc0f30fc
noncomputable def c562tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3700dc334ff1c3c43f1cfc7ff1
noncomputable def c562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c562tll c562tlr
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcf3c3cccf30fcffcef338fce3038fcdff34c0233380f3
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c562t⟩
theorem c562tll_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tll.values = true := by
  decide +kernel
theorem c562tlr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tlr.values = true := by
  decide +kernel
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c562tll c562tlr (by decide +kernel) c562tll_closed c562tlr_closed
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 1095381597
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xdc034ff10fc73f1ffc703103c703c00c003c00c70f1
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3333bccec3cffcd300b3cdc3343cd3f34c0e
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 1095389597
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dffc400dcfc7cf10fc4ff1c3c703103c403c00c3030c0f0cf1
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3f33b0ce33380f3f038c02303bfcdcf34fcd00080ce
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 1095413597
noncomputable def c565tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03c330f03f30cccc00f30cfcc33c3000cc33030000c030300f0c03330
noncomputable def c565tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc0d30c34c3f1033c4ccf130034cf31003c4cc3133cf0c03130cc4c0f1
noncomputable def c565tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c565tll c565tlr
noncomputable def c565trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cc2ccf0b3f02cf00b3302cc30803cd30f340ccd00334c0cd333373002
noncomputable def c565trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf3cf3cc30f3cc33b3ccecc3cf330e0fc3b3c0ecc0383c0e0cc3b3f0e
noncomputable def c565tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c565trl c565trr
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c565t⟩
theorem c565tll_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tll.values = true := by
  decide +kernel
theorem c565tlr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tlr.values = true := by
  decide +kernel
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c565tll c565tlr (by decide +kernel) c565tll_closed c565tlr_closed
theorem c565trl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trl.values = true := by
  decide +kernel
theorem c565trr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trr.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c565trl c565trr (by decide +kernel) c565trl_closed c565trr_closed
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 1095429597
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1300c4cc3133cc4cc3c000c00c30300f0cf3c
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf30c0383c0e0c3cf3f02cc00b3c0203c0b33c2
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
