import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part105
noncomputable def c632M : Machine 4 := unpackMachine4 8706345197
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc80c100f433d3cf0cfc00c033030f0ffc
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfff3ff0f033fccff3cfff33fcbc33fccfc0f
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 15106345197
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff30cbc33030403033f003d
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 18946345197
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffc03d30cbcfc00c0cfc0307c33
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 1109545137
noncomputable def c635tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf00c3c0f0f0033c00fc0003c000c000f0033c0303c
noncomputable def c635tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfd030f400fd0c3f40fc1033f000c100f04003d
noncomputable def c635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c635tll c635tlr
noncomputable def c635trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc38f00e0f038fc0e0f0c8333200ff433fd0c0c8300e
noncomputable def c635trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf33f0ccf3333c3ccfcce0c338f0ce0f338f033
noncomputable def c635tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c635trl c635trr
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c635t⟩
theorem c635tll_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tll.values = true := by
  decide +kernel
theorem c635tlr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlr.values = true := by
  decide +kernel
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c635tll c635tlr (by decide +kernel) c635tll_closed c635tlr_closed
theorem c635trl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trl.values = true := by
  decide +kernel
theorem c635trr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trr.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c635trl c635trr (by decide +kernel) c635trl_closed c635trr_closed
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 1141544877
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f43cc03043c10fc00cc00c00f033c0ccc
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0cc0fe33f83fec0f8c3e0ff4c3200fbc3e
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 1141544937
noncomputable def c637tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff303ccc0cf300f0c000c00c3000c3030cc
noncomputable def c637tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c83ffd0c0c83cfd000f40c3d0c3f433fd
noncomputable def c637tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c637tll c637tlr
noncomputable def c637trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff8f0fe3f3f8f33e0fcc8f03e3f0f8ff3e
noncomputable def c637trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffccfcf33cfccff333c0ccfc333ccccf0f3
noncomputable def c637tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c637trl c637trr
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c637t⟩
theorem c637tll_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tll.values = true := by
  decide +kernel
theorem c637tlr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tlr.values = true := by
  decide +kernel
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c637tll c637tlr (by decide +kernel) c637tll_closed c637tlr_closed
theorem c637trl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637trl.values = true := by
  decide +kernel
theorem c637trr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637trr.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c637trl c637trr (by decide +kernel) c637trl_closed c637trr_closed
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 1141544977
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffd033f403fd003f403c1000f430fd03f300ccc00f3000cc000c00cf00c33000c1
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30f3cc33f33c0cc33fe0fff830f30c3f8033e0ccf8303e00cc80f323c0f83cfe
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 1141545137
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40c10f04cfc00c03f003f03fc
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfe3ff8c3e33f43fd30cbc3e
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 1141545157
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfe3ff8c3e0ff4c32f0f80fd0f0403d0ff003003f0cfc0304cfd
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 1157545137
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff4c3233380c100c0cf0c0f003d
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 21647144817
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30c8ccef0cc03d00c0cf003043fd
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 1173544837
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333bc3303f4c3230380c10f0400c00c00f00c3003d
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 1173544857
noncomputable def c644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c8cce03040300c3003d
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c644t⟩
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  decide +kernel
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 1173544937
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33320fcc80c3d0c0c83c3203c3000c1000c00c3000c30003d
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccff333c3ccfcf33c0ccfc330f33833ce0ff38f333
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 1173544957
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf033000f430320c3380301000c0030c0300400c1
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 1173545037
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff4c3233380c100c0cf00cf003d
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 1173545057
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef0cc03dc0f4c3203070c100c033cccf0cc1
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 1173545137
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc830320f0c800fd000f40c3d033f400c100cf00f3c000f00030003c00cf0030f003c1
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffccfcf33cfccff333f0ccf3333c3cc3fce0f33833ce0fc38300e0f038330e0c338f033
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 2456744817
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33df30403dc0f70c100c30300304cc1
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f333bccef0cccf23cf7f3d30cbcf2
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 15256744817
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f433d3cf7f3d00f4c3d00c3c300307c3d
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bccef0cfcf230cbc3233cbc0e
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 2463144817
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f3038ccef0cc03d03f40c100c00f00f04c32
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 8863144817
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce0f3383c320ccc83f32000f40c3d000c00c30003043032
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3cfcf33cfccfff33ccccff330ff38f0333f0ccf0f3
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 2) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 15263144817
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30c8ccef0cc03d00c0cf003043fd
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 21663144817
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc38300e0f03833320c0c83c320fcc800fd000f40c3d003040030003c00cf000f040cfd
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc0c3f00cfcfff33f3ccf3f3000fcff333f0ccf3330ff3830ce0f33833ce3c0ccf0f3
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 2) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 1189545137
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0cfc3e33fbcfe0ff4c3203f4cfdf3f4c3e
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 1205544837
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300f4c3233f83cc00c000c03300c1
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 1205544857
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3230f8cfe030403d00c00cc0f300fd
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 1205544877
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03043c100f40cc00c00f00fc03cc
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3fe3ff80fe30c803e30f8cfe
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 1205544957
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3330f83fd30c8cfe00f40c10f043cc00c00cc0c040fd
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 1205544977
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f0403d03f43cc00c03f003300c1
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfc3333cc3fe0cc8c3e33f8ffe
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 1205545037
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8c3200f4cfdf3f7c3e
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 1205545057
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf7ffc03043fc00c0cfcf3f0ffc
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc3233f7cfd30cbc3e
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 1205545077
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c8cfe03040300ff003d
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 1205545137
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3330f83fd30c8cfe00f40c10f040fc00c03f00ff00fd
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 1205545157
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffef0ccc3e0ff4c3233f83c100f43fc00c00fc03040fd
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 1208744817
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c8cfe00f403003043fd
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 21695144817
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3ff8c3e33fbc330ff403d03f40c100c03f00f04c32
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 2498344897
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c100f4c3203303cc00c000cc0300c1
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cf333c3cfcfccff303cf0f30fcc00f
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 8898344857
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf30cbc3303040300c3003d
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 8898344897
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0cc0f30fcc03d00c030c0304c32
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 8898344937
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c803d0cf4c320c30f0c00c000c30300c1
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0ff0cff33f3cff0f
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 8898344957
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf000f430323c0cc0301000c0030c0300400c1
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 8898344997
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc803330c8f3233c80c100f430c00c0c0c3c3033d
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fff3003fcf3fccc0f30fcfc0f
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 8898345057
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33333c03dc0f4c3203070c100c033cccf0cc1
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 8898345077
noncomputable def c676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333fcf2f0c8cf2f0cc03dfcf00c10cf003030f3c3c3cf0c32
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c676t⟩
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  decide +kernel
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 8898345097
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff20cf4c323cc8f3c0304c3c00c03300cf003d
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fff3f03fcf3fccccf33fcff0f
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 8898345177
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf033003c80cf20ccc830320f0c83f32000f40f3c003040c3c000c0003c00cf00c3d
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0c33c330f0fc3c3ccf0c03cf3f33ffccf0f33ccccff333f3cc3c0f
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 8898345197
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff20cf4c323cc8f3c0304c3c00c03300cf003d
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf033cccff33fff3f03fcf3fccc0f30fcff0f
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 10178344817
noncomputable def c680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333fcf2f0c8cf2f0cff3d0cf4f3d30f4030030403df0f4c32
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c680t⟩
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  decide +kernel
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 11461544817
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf04cc10f040c100c303003c30c1
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f30ef0ccc0ec0f40fd30c830e
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 11477544817
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30e03c383c320ccc83f32000f40c3d000c00c30003043032
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3cfff30c33c3ccf3c3ccfcf33f0ccf3333fcccf3f3
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 15298344937
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00f4c32f0cfc0c00c000c30300c1
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 21698344837
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00f4c32f0cc3cc00c000c03300c1
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 21698344937
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc80c100f433d33303cc00c03300c30fcc
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff3cfff33fcbc33fccfc3f
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 21698344997
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30c3fc0f33033cc03f3000f43032000c003cc00304f033
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 2) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 21698345097
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30cbc3303040300ff003d
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 21698345177
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcbc3333fc03d00c03fc0304c32
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 21698345197
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc330fcc03d00c03fc0304c32
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 207464877
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f040cc00c00f0c3c30cc
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030038c0e000c03200f40fdc3f4c32
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 527464877
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00c00e00c8c3230383c100f40cc00c00f003040fd
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 447464877
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c803d0cf43cc00c033003300c1
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe030c33e33c8ff200f80fe
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 511464877
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3200f80c100c00cc0c0403d
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 3845864897
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc1c3c00cc00c303003c30cc
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c8c3230380fd3f0403dc0f70fd
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 3871464897
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e003c0fd00c8c3203043c100c00f0033003d
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 3877864897
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30fbc3e00c8cfdf3f4c3200f40c10f040f000c3c3003300fd
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 10277864897
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30fbc3e00c8cfdf3f4c3200f40c10f040f000c3c3003300fd
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 14092264897
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f04cf003300f000c0c30c3c30cc
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce00fcc32c038c0ecff403203f70fd0ff7032
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 14108264897
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e00fcc3203f403200380c10f040f000c0c30033003d
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 14140264897
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43c100f40cc00c0c300fc00c1
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fe3ff80fe30c83f230f8cfe
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 20485864897
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1c3300c1c3070f000c303003c00cc
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f4c32303b03dcf04fc100f40fd
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 20517864897
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f803f30c8cfdf3f4c3e00f40c10f040f000c3c3003300fd
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 23055464897
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c830f203ff4003d00ff430320030403cc03f300ff0000c003f0003300fc1
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00ffc00ff303fcc3ff000fc33ce0ff383ff20cfc80ff20c338c03f
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 2) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 23087464897
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf03f0c0c800f20c3f80fc1000f400cc000c003f00030403fd
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 2) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 24706664897
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c803d0cf43cc00c033003300c1
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3c333c8ff2030c03f
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 24770664897
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc32030c0c100c00cc0c0403d
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 2664937
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc833d30c8f320f300c100c0330033003d
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 2664957
noncomputable def c708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf4c320c0403003300c1
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c708t⟩
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  decide +kernel
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 207464977
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x651603de92572600f7a49011603de924002000058d0008783d63574580f7a490000000c8064c90007ba00008001e0b08b90007ba0000000006000001e0f180a2e4001ee8000041e3201
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24c9000040322e4001d90c04580f093e65160002479726000091ea2e4000100c0458000382000003c1e497240000382a2e8001d7764ca00075dd64900000e09745800091e
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599684838877) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e0783c0038000), (unpackWindows 12 3 5 0x932945d08ba4992a2e445c9726328b5d16022c0020000), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 2) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599684838877) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 399464977
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf400c100f040cf0000c030300ccc000cc
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3330cc0033030c300e033f4303200cc8330e
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 2) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 527464977
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f403c1000f40ccc000c00cf00033000c1
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3330cc0033030c300e0c0c803320ccc8330e
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 2) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 719464977
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x21e5158d6658000f29400000032010001288c804002000058d000079446017678000a1c000000006032c48000180b69e0000600002000792c
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8bb00077cb5db40001f4c04580f2b466658000120f5960000483b6b2000183800000f28925db4000f2f40458000382cb3200018388bb0014d3e
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3682397600933) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e479440038000), (unpackWindows 9 3 5 0x2edab6b396648bb6b2c6658022c0020000), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 2) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3682397600933) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 783464977
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2545800089da51600022740021dcd48d0000e68c804002000048d4c9600022765458007744a516001dd100020007724000000006000001dcd1804c96001dd100000003201
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9528001d6ee94a00075bb011203ba4d889900075bb4ca8001d6ed32a00eea2e952803ba8b800000ee69292e20000e0a8b88000382226403ba8ba94a00eea2e
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387829634) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1dc77340038000), (unpackWindows 10 3 5 0x294a4a944ca844ca945ca8b4c9602240020000), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 2) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387829634) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 847464977
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd033f400c100f04003d303300ccc000c00cf000330cccc
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3333cc330eccc38c033cccc8300ecc0c803320cccb300e
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 2) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 1103464977
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfd000f4c03d0cf0730c100f0733c1003040ccc3333000cc000c00cf03033030c1
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303ccccf3ccc3b300e0cc38c033cccc803320ccc83032033f4ccfdcc0c8300e
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 2) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 1167464977
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c80332000f400fd033f40fcc0030400cc000c00cf000f3003c1
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f333fccc033303ccccf30c038330e0c3c833f20ffc83f0e
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 2) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 15391464977
noncomputable def c717tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0043cccf3000133c00cc00c00f0c3c30cc
noncomputable def c717tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf43c1cf04fc103070c10c073013c04cc1
noncomputable def c717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c717tll c717tlr
noncomputable def c717trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb332c3f43fd0cf733d03f73fd
noncomputable def c717trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cfccce3fc8c0e3c38fce
noncomputable def c717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c717trl c717trr
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c717t⟩
theorem c717tll_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tll.values = true := by
  decide +kernel
theorem c717tlr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tlr.values = true := by
  decide +kernel
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c717tll c717tlr (by decide +kernel) c717tll_closed c717tlr_closed
theorem c717trl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717trl.values = true := by
  decide +kernel
theorem c717trr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717trr.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c717trl c717trr (by decide +kernel) c717trl_closed c717trr_closed
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 111464977
noncomputable def c718tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x915001296400092966d100448259b5401132966d51355000091c000000006000001dcd18000019b346000020007724
noncomputable def c718tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8000123400039a32010001668c8053554a529642454094a59135502529642455294a5900000003201
noncomputable def c718tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328487147876) c718tll c718tlr
noncomputable def c718trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x226a094b2a889a8012caa0122094b2a80004b3669200099b352340448000382000003b9a480024b368a6
noncomputable def c718trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x226b296556c89a825955b0123296556c89a800753b226b294b2a804480eeab601132cdaad8048825955b
noncomputable def c718tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19539504298) c718trl c718trr
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 568120461) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1296412ccb3694a4094800900eecd9a77340038000), (unpackWindows 5 3 5 0x1135012202240020000), c718t⟩
theorem c718tll_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tll.values = true := by
  decide +kernel
theorem c718tlr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tlr.values = true := by
  decide +kernel
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328487147876) c718tll c718tlr (by decide +kernel) c718tll_closed c718tlr_closed
theorem c718trl_closed : every (GhostNGram.checkLocal c718M c718S 2) c718trl.values = true := by
  decide +kernel
theorem c718trr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718trr.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19539504298) c718trl c718trr (by decide +kernel) c718trl_closed c718trr_closed
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 2) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 568120461) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 175464977
noncomputable def c719tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x13762d6b8540112786f1713761d6b8544dd803ae1509361d6b85424d8b5ae1500022e1bc4c4dd8001e1500006f0f180000000006000001e0f1800008001e09093600eb854
noncomputable def c719tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4dd875c2bb49362d70aed24d803c2bb537600f0aed24d875c2bb40021e0f48d0009bc3d23400061e32010000000c80400041e3201000800012353760000a9d
noncomputable def c719tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18436176988) c719tll c719tlr
noncomputable def c719trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11203c2ef8044c378bbe226e75c36c8049ad70db2226eb5c36c800243789a6226e03c36c800000f079201120000e0aeca800038200010de1e480499d70db2
noncomputable def c719trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x126b86d98c89bae1b663226e001d90c0499e1b663226e786d98eeca9d6b5c29b2ab5ad70aeca80eb5c2bb2a001d70a6ca80eb5c29b2a75ad70aecaad6b5c2
noncomputable def c719tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2665698325954) c719trl c719trr
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1337393089261) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x2e1b3c370de16b81d7001e1bc3cf07ad6b3ad603ac0038000), (unpackWindows 7 3 5 0x44dc049a6ec24d802240020000), c719t⟩
theorem c719tll_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tll.values = true := by
  decide +kernel
theorem c719tlr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tlr.values = true := by
  decide +kernel
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18436176988) c719tll c719tlr (by decide +kernel) c719tll_closed c719tlr_closed
theorem c719trl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719trl.values = true := by
  decide +kernel
theorem c719trr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719trr.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2665698325954) c719trl c719trr (by decide +kernel) c719trl_closed c719trr_closed
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1337393089261) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 431464977
noncomputable def c720tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc300c0c0f030000c000c000f0033c0300c
noncomputable def c720tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc800fd033f4003d0333000c100f040c3d
noncomputable def c720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c720tll c720tlr
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f30cf3033c30cfc033c00c3c030cc0c333e030f83c3e000f83c3200cc833320c0f83003
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c720t⟩
theorem c720tll_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tll.values = true := by
  decide +kernel
theorem c720tlr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tlr.values = true := by
  decide +kernel
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c720tll c720tlr (by decide +kernel) c720tll_closed c720tlr_closed
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 2) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 495464977
noncomputable def c721tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c1000f40fcc0ff3000c10c33003cc000c00cf00033033cc
noncomputable def c721tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc830323c0c803320fcf400fd00cf4333d03cf40cfd
noncomputable def c721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c721tll c721tlr
noncomputable def c721trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf8fff20c0f8033e0cfc8f3f23c3c83cf23f3c83ff2
noncomputable def c721trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff0c33c33cf0c3fc33c30c3cc30fcf8f0030c30cfcc3
noncomputable def c721tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c721trl c721trr
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c721t⟩
theorem c721tll_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tll.values = true := by
  decide +kernel
theorem c721tlr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tlr.values = true := by
  decide +kernel
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c721tll c721tlr (by decide +kernel) c721tll_closed c721tlr_closed
theorem c721trl_closed : every (GhostNGram.checkLocal c721M c721S 2) c721trl.values = true := by
  decide +kernel
theorem c721trr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721trr.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c721trl c721trr (by decide +kernel) c721trl_closed c721trr_closed
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 2) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 559464977
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcc33c00cf0c30c0f8303200cc8333e003f403c1000f400cc000c00cf0003040cfd
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 2) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 751464977
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x21e5158d6e5a000f29400000032010001288c804002000058d000079446017778000a1c000000006032d48000180bede0000600002000792c
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8bb80077cb5df60001f4c04580f2bc66e5a000120f7968000483bef20001a3800000f28925df6000f2f40458000382cb720001a388bb8014dbe
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3819970772133) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e479440038000), (unpackWindows 9 3 5 0x2efbbef396e48bbef2d6e5a022c0020000), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3819970772133) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 815464977
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2755800089dad5600022740021dcd48d0000e68c804002000048d4cd600022767558007744ad56001dd100020007724000000006000001dcd1804cd6001dd100000003201
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9d6a001d6eeb5a80075bb011203ba6d889980075bb4cea001d6ed33a80eeaae9d6a03baab800000ee6929ae20000e0aab88000382226603baabab5a80eeaae
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387829634) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1dc77340038000), (unpackWindows 10 3 5 0x2b5aceb54cea44ceb55ceab4cd602240020000), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 2) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387829634) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 879464977
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cbf032000f400fd033f7f0cc0030400cc000c00cf03c33003c1
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf3ff3cff0333c3cff0f33ccfbf33e0c0fbf03e0ccf8f033
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 2) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 1071464977
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x332033f43032000f400c100f0400fd03f3003cc0cf3000cc000c00cf00c3303fcc
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffccfff30cfcc3cf33f3ccf3f30c3cc3f3e3c0cc333e0c0f8033e03cf8f0f3
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 69864997
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc1c3c00cc00c303003c30cc
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc0e0c0f30303f70fd3f0403dc0f4c32
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 73064997
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0700103070c103330cc00c00f0c3c0001
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033038303cc0f0fd3f0403d03f4c32
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 76264997
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0403dc3043c1cf040ccc3330f000c00f033c00c1
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf033038cce0c0f03230cb3fdc3f43fd00cb00e
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 79464997
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f040cc00c00f0c3c30cc
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c00c303cc0cc3200f40fdc3f4c0e
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 101864997
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f830330c8cfdf3f4c3e00f40c10f040f000c3c3003300fd
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 105064997
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f07001f0040c103330cc00c00f0c3c0001
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0cc3e0c0f30303f70fd3f07fc100f4c32
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 111464997
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c304cc1f3040ccc3300f000c3030c3c00c1
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03f00c303cc0f0fd30cb03dff0403d03f4c3e
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 130664997
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30c83030304030033003d
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 197864997
noncomputable def c735tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330ff0c0303f000c303033c33f0
noncomputable def c735tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf73c13f04cc1cf300c1c3043c1
noncomputable def c735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c735tll c735tlr
noncomputable def c735trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c8c3203cb3fd03f70fd0ff7032
noncomputable def c735trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0cfcecfc8c0e3338c03
noncomputable def c735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c735trl c735trr
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c735t⟩
theorem c735tll_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tll.values = true := by
  decide +kernel
theorem c735tlr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tlr.values = true := by
  decide +kernel
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c735tll c735tlr (by decide +kernel) c735tll_closed c735tlr_closed
theorem c735trl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735trl.values = true := by
  decide +kernel
theorem c735trr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735trr.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c735trl c735trr (by decide +kernel) c735trl_closed c735trr_closed
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 201064997
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d3f0403d0f040c1c3073c100040ccc3333f000c03f03fc3001
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf033f38c0e33383030fc80f2c3cb3fdc3f43fd30cb3f2
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 204264997
noncomputable def c737tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cccfc0ff00330cf000c00f0c3c03f0
noncomputable def c737tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff4fc1c3043c1cf0403d
noncomputable def c737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c737tll c737tlr
noncomputable def c737trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ecfc800ec03b0f2c0c8c3203c83f2
noncomputable def c737trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f3cec338cce0f38fce
noncomputable def c737tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c737trl c737trr
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c737t⟩
theorem c737tll_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tll.values = true := by
  decide +kernel
theorem c737tlr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tlr.values = true := by
  decide +kernel
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c737tll c737tlr (by decide +kernel) c737tll_closed c737tlr_closed
theorem c737trl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737trl.values = true := by
  decide +kernel
theorem c737trr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737trr.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c737trl c737trr (by decide +kernel) c737trl_closed c737trr_closed
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 1538664997
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c03d00c00cc0304c32
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 2818664997
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c8303030c0c100c00cc000403d
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 7938664997
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c03d00c00cc0304c32
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 9218664997
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c8303030c0c100c00cc000403d
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 15618664997
noncomputable def c742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0c3c30f30330c83033c0f0c130040c1000403003330ccc00403d
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c742t⟩
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  decide +kernel
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 16898664997
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c03d00c00cc0304c32
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 22018664997
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c03d00c00cc0304c32
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 386664997
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff20c0cc323cc8cf2030403d00c00cc0f3033d
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 450664997
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c003d0c0c80301000c000cc0300400c1
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 517864997
noncomputable def c747tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c0330cf0cfc300cccc00f000c30300cc30f0
noncomputable def c747tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f73c13f0403dc304cc10f333cc03043c1
noncomputable def c747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c747tll c747tlr
noncomputable def c747trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb03230c8f320ff73fdccf40fdc3f4032
noncomputable def c747trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f3033c38cce003b00e3038fce
noncomputable def c747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c747trl c747trr
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c747t⟩
theorem c747tll_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tll.values = true := by
  decide +kernel
theorem c747tlr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tlr.values = true := by
  decide +kernel
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c747tll c747tlr (by decide +kernel) c747tll_closed c747tlr_closed
theorem c747trl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747trl.values = true := by
  decide +kernel
theorem c747trr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747trr.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c747trl c747trr (by decide +kernel) c747trl_closed c747trr_closed
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 521064997
noncomputable def c748tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0043cccf3000133c00cc00c00f0c3c30cc
noncomputable def c748tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3f0403dc0f43c1cc040c1c3073c1
noncomputable def c748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c748tll c748tlr
noncomputable def c748trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0c8c323ccb3fd03f70fd0ff4032
noncomputable def c748trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033f38303cc0cf0e003b00e3038cce
noncomputable def c748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c748trl c748trr
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c748t⟩
theorem c748tll_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tll.values = true := by
  decide +kernel
theorem c748tlr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tlr.values = true := by
  decide +kernel
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c748tll c748tlr (by decide +kernel) c748tll_closed c748tlr_closed
theorem c748trl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748trl.values = true := by
  decide +kernel
theorem c748trr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748trr.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c748trl c748trr (by decide +kernel) c748trl_closed c748trr_closed
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 524264997
noncomputable def c749tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf300c103330cc0f303f0cfc30f000c00f033c0ff0
noncomputable def c749tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0fd0ff73fd00f433d0f073c13f040fd
noncomputable def c749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c749tll c749tlr
noncomputable def c749trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0ecfc8ff2003b0f233c8f320ccb33203c83f2
noncomputable def c749trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f3ce3f38303c338ccecc38f0e03383ce
noncomputable def c749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c749trl c749trr
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c749t⟩
theorem c749tll_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tll.values = true := by
  decide +kernel
theorem c749tlr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tlr.values = true := by
  decide +kernel
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c749tll c749tlr (by decide +kernel) c749tll_closed c749tlr_closed
theorem c749trl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749trl.values = true := by
  decide +kernel
theorem c749trr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749trr.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c749trl c749trr (by decide +kernel) c749trl_closed c749trr_closed
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 527464997
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfd0c0c8003d030f400fd0333000c1000c000f00033003c1
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c33330ccc0300c0cc3030f038330e0f0c833320c038c003
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 2) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 559464997
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfd0c0c8003d030f400fd0333000c1000c000f00033003c1
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c33f30cfc0300c0cf3030f0f8333e0f0c833320c0f8f003
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 2) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 709864997
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd00f703d33040c1c307cc10333cf0c033c3000c303033c30cc
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330cccc33f0cf3333338c32f038ffd0ff73fdfff7cce
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 713064997
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70c100f703d03330cc00c0cf0f3c00c1
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccccce3ff7ffd30cbcce
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 716264997
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfdff0403dcf070c10f04fc1c333cf003330f000c00f033c00c1
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33f338c0e333833330c8032c0c8ffd0ff73fdfff700e
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 770664997
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330ccf03d30cb333f3070c133070cc00c00cc030403d
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 2178664997
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc304cc1f3070cc00c303003300c1
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf3330c8333cccff33
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 3458664997
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccc03d03070c1000403003330ccc004c32
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 8578664997
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c33333cc00f030403d00c0c0c0330c32
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 9858664997
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03c030f00ccc30323c0c830f3000f403010030430cc000c000cc03004303d
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 2) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 16258664997
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307c01030400100c00ccc333001
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf3330c8333cccff33
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 1029864997
noncomputable def c761tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c33c33f0c0300f000c3030ccc30f0
noncomputable def c761tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040c1c3303cccf330c1
noncomputable def c761tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c761tll c761tlr
noncomputable def c761trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf320ff73fd30c80fdc0f433dccf70fd
noncomputable def c761trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cc333cccccce3fc8c0e3c38fce
noncomputable def c761tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c761trl c761trr
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c761t⟩
theorem c761tll_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tll.values = true := by
  decide +kernel
theorem c761tlr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tlr.values = true := by
  decide +kernel
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c761tll c761tlr (by decide +kernel) c761tll_closed c761tlr_closed
theorem c761trl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761trl.values = true := by
  decide +kernel
theorem c761trr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761trr.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c761trl c761trr (by decide +kernel) c761trl_closed c761trr_closed
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 1033064997
noncomputable def c762tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x1c3303cccf30cf000c00f0c3c00cc
noncomputable def c762tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf73c13f070c10c0730103043c1
noncomputable def c762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c762tll c762tlr
noncomputable def c762trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccb3fd30cb0fd0cf733d03f43fd
noncomputable def c762trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccccce3fc8c0e3c38fce
noncomputable def c762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c762trl c762trr
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c762t⟩
theorem c762tll_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tll.values = true := by
  decide +kernel
theorem c762tlr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tlr.values = true := by
  decide +kernel
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c762tll c762tlr (by decide +kernel) c762tll_closed c762tlr_closed
theorem c762trl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762trl.values = true := by
  decide +kernel
theorem c762trr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762trr.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c762trl c762trr (by decide +kernel) c762trl_closed c762trr_closed
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 1036264997
noncomputable def c763tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf300c103330cc0f303f0cfc30f000c00f033c0ff0
noncomputable def c763tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0fd0ff73fd00f433d0f073c13f040fd
noncomputable def c763tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c763tll c763tlr
noncomputable def c763trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0ecfc8ff2003b0f233c8f320ccb33203c83f2
noncomputable def c763trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf3ce3f38333c338ccecc38f0e03383ce
noncomputable def c763tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c763trl c763trr
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c763t⟩
theorem c763tll_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tll.values = true := by
  decide +kernel
theorem c763tlr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tlr.values = true := by
  decide +kernel
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c763tll c763tlr (by decide +kernel) c763tll_closed c763tlr_closed
theorem c763trl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763trl.values = true := by
  decide +kernel
theorem c763trr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763trr.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c763trl c763trr (by decide +kernel) c763trl_closed c763trr_closed
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 1090664997
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff20cccc323cc8cf2030403d00c00cc0f3033d
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 1157864997
noncomputable def c765tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ccc30ff0003300cc3c03f000c3030ccc33f0
noncomputable def c765tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f43c1cf04fc103070c1c3303cccf30cc1
noncomputable def c765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c765tll c765tlr
noncomputable def c765trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc8f3203cb0f20ff73fdccf40fdc3f4c32
noncomputable def c765trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf03330cc3333338fce3c380cec338033
noncomputable def c765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c765trl c765trr
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c765t⟩
theorem c765tll_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tll.values = true := by
  decide +kernel
theorem c765tlr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tlr.values = true := by
  decide +kernel
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c765tll c765tlr (by decide +kernel) c765tll_closed c765tlr_closed
theorem c765trl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765trl.values = true := by
  decide +kernel
theorem c765trr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765trr.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c765trl c765trr (by decide +kernel) c765trl_closed c765trr_closed
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 1161064997
noncomputable def c766tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0043cccf300013fc00cc00c03f0cfc30cc
noncomputable def c766tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3f0403dc0f43c1cc040c1c3073c1
noncomputable def c766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c766tll c766tlr
noncomputable def c766trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23cc80f2c3cb3fd03f70fd0ff4c32
noncomputable def c766trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333f38333cccf0ce3038f0e0338cce
noncomputable def c766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c766trl c766trr
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c766t⟩
theorem c766tll_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tll.values = true := by
  decide +kernel
theorem c766tlr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tlr.values = true := by
  decide +kernel
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c766tll c766tlr (by decide +kernel) c766tll_closed c766tlr_closed
theorem c766trl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766trl.values = true := by
  decide +kernel
theorem c766trr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766trr.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c766trl c766trr (by decide +kernel) c766trl_closed c766trr_closed
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 1164264997
noncomputable def c767tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf300c103330cc0f303f0cfc30f000c00f033c0ff0
noncomputable def c767tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0fd0ff73fd00f433d0f073c13f040fd
noncomputable def c767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c767tll c767tlr
noncomputable def c767trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0ecfc8ff2003b0f233c8f320ccb33203c83f2
noncomputable def c767trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf3ce3f38333c338ccecc38f0e03383ce
noncomputable def c767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c767trl c767trr
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c767t⟩
theorem c767tll_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tll.values = true := by
  decide +kernel
theorem c767tlr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tlr.values = true := by
  decide +kernel
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c767tll c767tlr (by decide +kernel) c767tll_closed c767tlr_closed
theorem c767trl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767trl.values = true := by
  decide +kernel
theorem c767trr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767trr.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c767trl c767trr (by decide +kernel) c767trl_closed c767trr_closed
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 207465037
noncomputable def c768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070fc03070c1c3c0c3c00c3c3003c00fc
noncomputable def c768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec00c03230c8c0ec3f4cfdff0403d03f7cfd
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c768t⟩
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tl.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tr.values = true := by
  decide +kernel
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part105
