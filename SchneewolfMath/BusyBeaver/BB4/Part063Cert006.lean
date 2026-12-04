import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part063
noncomputable def c636M : Machine 4 := unpackMachine4 18047661207
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff40fd33f7cfd30c7c31000300000c43f1
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3ffbc0330cbc3233fbc3f
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 18687661207
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cfc3f30c8cfe3ff8cff
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 1286069287
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc4fff133fc7cff10ffc7003103fc7c0cc00000c0cc000c70ff1
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf3b000f0cf3b33ce3cf3b03f230fc83032003f700fd00fcbc3f2
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 2566069287
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc4fff133fc7cff10ffc7003103fc7c0cc00000c0cc000c70ff1
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf3b000f0cf3b33ce3cf3b03f230fc83032003f700fd00fcbc3f2
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 3846069287
noncomputable def c640tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c40031c00c43031c0330c0cc00000c00000333c0cc
noncomputable def c640tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f73ff13ffc7fff133fc7cff1c03c40ff1c3fc43ff1
noncomputable def c640tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c640tll c640tlr
noncomputable def c640trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03b03f230fcbc3f20c0c8f0320c3f730fd000c803f2
noncomputable def c640trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000f3cf3bf3ce0003c33cec0f38c3cef0f3b33ce
noncomputable def c640tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c640trl c640trr
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c640t⟩
theorem c640tll_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tll.values = true := by
  decide +kernel
theorem c640tlr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tlr.values = true := by
  decide +kernel
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c640tll c640tlr (by decide +kernel) c640tll_closed c640tlr_closed
theorem c640trl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640trl.values = true := by
  decide +kernel
theorem c640trr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640trr.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c640trl c640trr (by decide +kernel) c640trl_closed c640trr_closed
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 7686069287
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc003c33ce0003c03f20c0c8f03200f3800fd0c0c40ff13033000003000000cc000c430fd
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 8966069287
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff4cffd303f40ff1003f4c3fd30cc40031300c4c3cc00000c0cc33f30cf31
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f3f0fcfc003c33ce0ff3b00cf0ffcb33f203fc803f2cc0cb30f20cfcb3ff2
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 10246069287
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc003cf00e0cf3bf032300c8303200fc800fd0c3c40ff1000c40000f0000c0cc3c0c4f0fd
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3300), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 15366069287
noncomputable def c644tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1000c700310c0c4c0cc0000000ccc0333c0cc
noncomputable def c644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f7fff1003f73ff133fc7cff10ffc4fff1
noncomputable def c644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c644tll c644tlr
noncomputable def c644trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf38c3f2f0fc803f2cc3f430323c0cb03f2
noncomputable def c644trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00fff3ce000ff33ce30f3bc3ce0cf38f3ce
noncomputable def c644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c644trl c644trr
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c644t⟩
theorem c644tll_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tll.values = true := by
  decide +kernel
theorem c644tlr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tlr.values = true := by
  decide +kernel
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c644tll c644tlr (by decide +kernel) c644tll_closed c644tlr_closed
theorem c644trl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trl.values = true := by
  decide +kernel
theorem c644trr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trr.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c644trl c644trr (by decide +kernel) c644trl_closed c644trr_closed
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 2) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 16646069287
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc4fff133fc7cff10ffc7003103fc7c0cc00000c0cc000c70ff1
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf3b003f0cf3b33ce3cf3b03f230fc83032003f700fd00fcbc3f2
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 20486069287
noncomputable def c646tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cc33f00c0cc00f30c3c000000c0c000f000fc0
noncomputable def c646tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd03fc400fd0cff40f3133f3000310ccc43f31
noncomputable def c646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c646tll c646tlr
noncomputable def c646trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ce03fc83ff23ffc833f20c0c8f0f200fc8f3f2
noncomputable def c646trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fff03ff03fff00ff0ff3b003f003fc03ff
noncomputable def c646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c646trl c646trr
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c646t⟩
theorem c646tll_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tll.values = true := by
  decide +kernel
theorem c646tlr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tlr.values = true := by
  decide +kernel
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c646tll c646tlr (by decide +kernel) c646tll_closed c646tlr_closed
theorem c646trl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646trl.values = true := by
  decide +kernel
theorem c646trr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646trr.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c646trl c646trr (by decide +kernel) c646trl_closed c646trr_closed
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 21766069287
noncomputable def c647tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33031003c40031c00c43031c0330c0cc00000c00000333c0cc
noncomputable def c647tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc43ff1cffc4fff1c3fc4cff1303c7c0f103fc7cff1
noncomputable def c647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c647tll c647tlr
noncomputable def c647trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03b03f230fcbc3f20c0c8f032c03f430fdcc3f403f2
noncomputable def c647trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00fcf3cefcf38003ff0f3833ce00f3b03ce30f3b33ce
noncomputable def c647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c647trl c647trr
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c647t⟩
theorem c647tll_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tll.values = true := by
  decide +kernel
theorem c647tlr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tlr.values = true := by
  decide +kernel
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c647tll c647tlr (by decide +kernel) c647tll_closed c647tlr_closed
theorem c647trl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647trl.values = true := by
  decide +kernel
theorem c647trr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647trr.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c647trl c647trr (by decide +kernel) c647trl_closed c647trr_closed
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 390069387
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc73cc00c730c000000cc0330cc
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c003300ccce30c8f320fc8fce
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 1030069387
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f103f73cc00c4331cc300cc00000c0c0330cc
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccfce30cc3330fc8ff230c8f3233c8cce
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 1286069487
noncomputable def c650tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3031f03f00031c00c700fc00000c000003f0c0fc
noncomputable def c650tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfdcffc4fff1fffc7cff103fc70ff133fc43ff1
noncomputable def c650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c650tll c650tlr
noncomputable def c650trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cec0fc8c3f2f0fc8f0320c3f730fd0c0c803f2
noncomputable def c650trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03ff3ce0c03f33ce30f3bc3ce0cf38f3ce
noncomputable def c650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c650trl c650trr
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c650t⟩
theorem c650tll_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tll.values = true := by
  decide +kernel
theorem c650tlr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tlr.values = true := by
  decide +kernel
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c650tll c650tlr (by decide +kernel) c650tll_closed c650tlr_closed
theorem c650trl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650trl.values = true := by
  decide +kernel
theorem c650trr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650trr.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c650trl c650trr (by decide +kernel) c650trl_closed c650trr_closed
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 2566069487
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303203ff4cffd00ff400fd303f4c3fd03fc40031300c4c3fc00000c0fc33ff0c03d
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf3f3fcfcc03c33ce0ff3b30cf0ffcb33f203fc803f20c3cb30f20cfcb3ff2
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 2) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 3846069487
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd0c3c730f103fc4003100003c000303f0f031
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03c33ceccf3803f2300c83032fc0c8f00e
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 2) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 8966069487
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff4303233cf4cc3d30cf400fd03fc4cffc000c4ccfc00000c0fc30ff0c03d
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf3f3fcfcc33f330fcfc3f3ccfcc03c33ce0ff3803f20c3c83cf203fcb3c0f
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 2) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 10246069487
noncomputable def c654tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x31303f0c3fc33ff303c0000030000c03030fc0
noncomputable def c654tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff4c3fd03ff400fd30cc4cf3103fc4c0fd
noncomputable def c654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c654tll c654tlr
noncomputable def c654trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc80ff20ffc833f2cc0cb30f200fcb33f2
noncomputable def c654trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f30cfccf3c3fce30c38cf0e0cf3b300f
noncomputable def c654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c654trl c654trr
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c654t⟩
theorem c654tll_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tll.values = true := by
  decide +kernel
theorem c654tlr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tlr.values = true := by
  decide +kernel
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c654tll c654tlr (by decide +kernel) c654tll_closed c654tlr_closed
theorem c654trl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654trl.values = true := by
  decide +kernel
theorem c654trr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654trr.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c654trl c654trr (by decide +kernel) c654trl_closed c654trr_closed
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 2) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 15366069487
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cecc0fc03f20c0cbf0320cf380ff1003f4003100000c0fc3c0c4f0fd
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 2) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 16646069487
noncomputable def c656tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc40031c00c4c0fc0000000fcc03f3c0fc
noncomputable def c656tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f7fff1003f73ff133fc7cff10ffc4fff1
noncomputable def c656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c656tll c656tlr
noncomputable def c656trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf38c3f2f0fc803f2cc3f430323c0cb03f2
noncomputable def c656trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0fff3ce0c0ff33ce30f3bc3ce0cf38f3ce
noncomputable def c656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c656trl c656trr
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c656t⟩
theorem c656tll_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tll.values = true := by
  decide +kernel
theorem c656tlr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tlr.values = true := by
  decide +kernel
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c656tll c656tlr (by decide +kernel) c656tll_closed c656tlr_closed
theorem c656trl_closed : every (GhostNGram.checkLocal c656M c656S 2) c656trl.values = true := by
  decide +kernel
theorem c656trr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656trr.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c656trl c656trr (by decide +kernel) c656trl_closed c656trr_closed
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 2) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 20486069487
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303f0c0c803f20cf380ff100000c0fc000c400fd
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 2) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 21766069487
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd33ff400fd303f4c3fd33ff0003100000c0fc30ff00ff1
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffff303fcc3ff33ff0ffc833ce00fc833f203fc83fce
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 2) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 390069587
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3f33fc00c433c0000300c0f333c
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c0c3330ccce30c8f320fc8fce
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 1030069587
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40310cc43f1c3f03fc00003c0c0f33fc
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f38cf30fccff230c8cf20fc8cce
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 1295669227
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff73fd3ff70fdffc40fd0ff73f1c0c43f10f3000000300cc00c4ff1
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfc03cfceff380cf0f38ccef338ff20fcb3f2ffcb3ce
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 1295669247
noncomputable def c662tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70310fc43cc000000c0330031
noncomputable def c662tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff70fdffc403d03f43fd
noncomputable def c662tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c662tll c662tlr
noncomputable def c662trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33bff2333b3f203cb0f20fc8ff2
noncomputable def c662trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00fcf38fceff380cf
noncomputable def c662tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c662trl c662trr
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c662t⟩
theorem c662tll_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tll.values = true := by
  decide +kernel
theorem c662tlr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tlr.values = true := by
  decide +kernel
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c662tll c662tlr (by decide +kernel) c662tll_closed c662tlr_closed
theorem c662trl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662trl.values = true := by
  decide +kernel
theorem c662trr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662trr.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c662trl c662trr (by decide +kernel) c662trl_closed c662trr_closed
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 1295669327
noncomputable def c663tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc70310c300cc0f300c00f003000003000cc0000c
noncomputable def c663tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ff103f70fd0fc73f1f0c4331ccc4ff1
noncomputable def c663tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c663tll c663tlr
noncomputable def c663trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff233c83f2cfcbc323ccbffdcff4ffd30cbf32
noncomputable def c663trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf3f3bfcef3383cecf3b00f
noncomputable def c663tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c663trl c663trr
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c663t⟩
theorem c663tll_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tll.values = true := by
  decide +kernel
theorem c663tlr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tlr.values = true := by
  decide +kernel
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c663tll c663tlr (by decide +kernel) c663tll_closed c663tlr_closed
theorem c663trl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663trl.values = true := by
  decide +kernel
theorem c663trr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663trr.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c663trl c663trr (by decide +kernel) c663trl_closed c663trr_closed
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 1295669347
noncomputable def c664tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc70310cc43cc000000c0330031
noncomputable def c664tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40fdcfc4ff1ffc70fd
noncomputable def c664tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c664tll c664tlr
noncomputable def c664trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33bff2333b3f230c8cf20fc8ff2
noncomputable def c664trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00fcf38fceff380cf
noncomputable def c664tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c664trl c664trr
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c664t⟩
theorem c664tll_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tll.values = true := by
  decide +kernel
theorem c664tlr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tlr.values = true := by
  decide +kernel
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c664tll c664tlr (by decide +kernel) c664tll_closed c664tlr_closed
theorem c664trl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664trl.values = true := by
  decide +kernel
theorem c664trr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664trr.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c664trl c664trr (by decide +kernel) c664trl_closed c664trr_closed
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 1295669427
noncomputable def c665tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f3c000000c0000f00fc
noncomputable def c665tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fd30f7c3d03f7ff100f73f1c0c43f13fc703d
noncomputable def c665tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c665tll c665tlr
noncomputable def c665trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc80ce0fcb3f23fcb0f233c8c323ff7ffd03cbcf2
noncomputable def c665trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03c0cfc33cfceff383ce333bccecf3800f
noncomputable def c665tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c665trl c665trr
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c665t⟩
theorem c665tll_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tll.values = true := by
  decide +kernel
theorem c665tlr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tlr.values = true := by
  decide +kernel
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c665tll c665tlr (by decide +kernel) c665tll_closed c665tlr_closed
theorem c665trl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665trl.values = true := by
  decide +kernel
theorem c665trr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665trr.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c665trl c665trr (by decide +kernel) c665trl_closed c665trr_closed
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 1295669447
noncomputable def c666tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc4c310fc73f10ff0031000003c03f3031
noncomputable def c666tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfd30f40fdc3f7cfd
noncomputable def c666tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c666tll c666tlr
noncomputable def c666trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce033b0ce3338ff2f0c83f2cfcbff2
noncomputable def c666trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c00fcf38fceff3b00f
noncomputable def c666tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c666trl c666trr
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c666t⟩
theorem c666tll_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tll.values = true := by
  decide +kernel
theorem c666tlr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tlr.values = true := by
  decide +kernel
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c666tll c666tlr (by decide +kernel) c666tll_closed c666tlr_closed
theorem c666trl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666trl.values = true := by
  decide +kernel
theorem c666trr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666trr.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c666trl c666trr (by decide +kernel) c666trl_closed c666trr_closed
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 1295669467
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc7fff1f3fc43ff1cffc40ff1c3fc4003100003003cc00c4cff1
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cfccf38f3cefcf38c3f2f0fc803f2c03f43032c0fc833ce
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 2) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 1295669527
noncomputable def c668tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c40fc0ff00310f033c000000c0c30003c
noncomputable def c668tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7ff103f70fd0fc73f1ccc4f31fcc4ff1
noncomputable def c668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c668tll c668tlr
noncomputable def c668trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333b3f23fcbff233cbcf23ff7ffd30c83f2
noncomputable def c668trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3ffce0f3b3ce3f3b00f
noncomputable def c668tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c668trl c668trr
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c668t⟩
theorem c668tll_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tll.values = true := by
  decide +kernel
theorem c668tlr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tlr.values = true := by
  decide +kernel
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c668tll c668tlr (by decide +kernel) c668tll_closed c668tlr_closed
theorem c668trl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668trl.values = true := by
  decide +kernel
theorem c668trr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668trr.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c668trl c668trr (by decide +kernel) c668trl_closed c668trr_closed
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 1295669567
noncomputable def c669tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70310fc43fc000003c03f0031
noncomputable def c669tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ffdfff43fdffc40fdc3f73fd
noncomputable def c669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c669tll c669tlr
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f00f3f3bfce033c3ce333bcce3fcb0f20fcb3f2ffcb3ce
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c669t⟩
theorem c669tll_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tll.values = true := by
  decide +kernel
theorem c669tlr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tlr.values = true := by
  decide +kernel
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c669tll c669tlr (by decide +kernel) c669tll_closed c669tlr_closed
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 2575669207
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cbffd30cb3fdc3f43fd3ff403d3fc7ff10fc400000c7031cfc40fd
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfc03cfceff380cf0f38ccef338ff20fcb3f2ffcb3ce
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 3919669207
noncomputable def c671tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f10000031c0c70f1
noncomputable def c671tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f200c8c320fc8ffdc3f43fdcff7ffd
noncomputable def c671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c671tll c671tlr
noncomputable def c671trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcef3383cecf380ceffc800e3038cce
noncomputable def c671trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f000f003003c0cf
noncomputable def c671tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c671trl c671trr
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c671t⟩
theorem c671tll_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tll.values = true := by
  decide +kernel
theorem c671tlr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tlr.values = true := by
  decide +kernel
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c671tll c671tlr (by decide +kernel) c671tll_closed c671tlr_closed
theorem c671trl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671trl.values = true := by
  decide +kernel
theorem c671trr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671trr.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c671trl c671trr (by decide +kernel) c671trl_closed c671trr_closed
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 4559669207
noncomputable def c672tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100f43f1cfc4ff1c0c40f10000c0000c70f1
noncomputable def c672tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c803230c80f2cff4ffd03f70fd0ff7ffd
noncomputable def c672tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c672tll c672tlr
noncomputable def c672trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce0f38c0e0338cce3fcbff2f3c83f2cfc800e
noncomputable def c672trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfc0cc00f3f3bfce00cf00f
noncomputable def c672tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c672trl c672trr
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c672t⟩
theorem c672tll_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tll.values = true := by
  decide +kernel
theorem c672tlr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tlr.values = true := by
  decide +kernel
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c672tll c672tlr (by decide +kernel) c672tll_closed c672tlr_closed
theorem c672trl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672trl.values = true := by
  decide +kernel
theorem c672trr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672trr.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c672trl c672trr (by decide +kernel) c672trl_closed c672trr_closed
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 5199669207
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2fff4c32cff70fd0ff4ffdffc73f13fc703100000310fc40fd
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfc03c003003c0cf3f383cecf38cce3fcbff2f33bfce
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 5839669207
noncomputable def c674tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dcfc4ff1ffc70310000c0000c43f1
noncomputable def c674tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2fff4c3203cb3fd03f70fd0ff4ffd
noncomputable def c674tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c674tll c674tlr
noncomputable def c674trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ce333bcce0f38ff2f3c83f2cfcbff2
noncomputable def c674trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00fff38033003c0cf
noncomputable def c674tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c674trl c674trr
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c674t⟩
theorem c674tll_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tll.values = true := by
  decide +kernel
theorem c674tlr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tlr.values = true := by
  decide +kernel
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c674tll c674tlr (by decide +kernel) c674tll_closed c674tlr_closed
theorem c674trl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674trl.values = true := by
  decide +kernel
theorem c674trr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674trr.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c674trl c674trr (by decide +kernel) c674trl_closed c674trr_closed
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 7695669207
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c803d03f40310000c003c003f1
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33cfce03c83f2333b00f
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 8975669207
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3233f43fd3ff4f310fc4c3100000310cc40fd
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03c0cfc33ccce0f38ff2f3c83f2ffc8fce
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 10255669207
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f3338fcecc3cc323cc83f1000003103f43f2
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 11599669207
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c83fd3ff40fd3cc43f133f4c31cf00031c300000c0000c00f00331
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f00f0c0cf03033cfce33383ce3fc8cf2f3c83f2ffc8c03
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 12239669207
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4c3230f43f100f4f3dff03f00f303c000000c003c00031
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cf0c3c00fc03f30f30ccfce00cc0ce03c83f23338f33
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 14095669227
noncomputable def c680tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf30fccc330ccc0f3300c3030c00000300000300cc
noncomputable def c680tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd00f703d03f73f13fc7c31c0c4c310fc7ff1
noncomputable def c680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c680tll c680tlr
noncomputable def c680trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2c3c8cf2f3c8c32f0c8ffd0ff73fdfff40f2
noncomputable def c680trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3ff3ce3f3bcceffc8cce0f3bfce
noncomputable def c680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c680trl c680trr
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c680t⟩
theorem c680tll_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tll.values = true := by
  decide +kernel
theorem c680tlr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tlr.values = true := by
  decide +kernel
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c680tll c680tlr (by decide +kernel) c680tll_closed c680tlr_closed
theorem c680trl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680trl.values = true := by
  decide +kernel
theorem c680trr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680trr.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c680trl c680trr (by decide +kernel) c680trl_closed c680trr_closed
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 14095669247
noncomputable def c681tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f100c70310fc4ccc0000c003030fcc
noncomputable def c681tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40fdffc403dc0f70fd
noncomputable def c681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c681tll c681tlr
noncomputable def c681trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccecfc8ff2ffcbcf203cb0f233c83f2
noncomputable def c681trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffffce0f3b3ce3f3b03f
noncomputable def c681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c681trl c681trr
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c681t⟩
theorem c681tll_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tll.values = true := by
  decide +kernel
theorem c681tlr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tlr.values = true := by
  decide +kernel
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c681tll c681tlr (by decide +kernel) c681tll_closed c681tlr_closed
theorem c681trl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681trl.values = true := by
  decide +kernel
theorem c681trr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681trr.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c681trl c681trr (by decide +kernel) c681trl_closed c681trr_closed
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 14095669327
noncomputable def c682tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc4ccc3f3330c303030c3c3000c3300fc0f000000c000c003c0300c
noncomputable def c682tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03f70fd0cf4c3df0f733d00f4ff1ffc43f130c7c31cfc703d
noncomputable def c682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c682tll c682tlr
noncomputable def c682trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcb3f23fcbcf2c3c8cf20fcbf32f0c8f32fff43fdcff4ffd30c80f2
noncomputable def c682trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffccff03f0cfc0ffff3b3ce3f3bccec338cce0f3803f
noncomputable def c682tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c682trl c682trr
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c682t⟩
theorem c682tll_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tll.values = true := by
  decide +kernel
theorem c682tlr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tlr.values = true := by
  decide +kernel
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c682tll c682tlr (by decide +kernel) c682tll_closed c682tlr_closed
theorem c682trl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682trl.values = true := by
  decide +kernel
theorem c682trr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682trr.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c682trl c682trr (by decide +kernel) c682trl_closed c682trr_closed
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 14095669347
noncomputable def c683tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c4f0c3330fcc3300fc00000c003c00c0c
noncomputable def c683tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff733d03f70fd00f703dcfc4ff1ffc433d
noncomputable def c683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c683tll c683tlr
noncomputable def c683trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbcf20fcb3f203cb0f2fff4c323cc8cf2
noncomputable def c683trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff3f3bfcef3383cecf3b03f
noncomputable def c683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c683trl c683trr
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c683t⟩
theorem c683tll_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tll.values = true := by
  decide +kernel
theorem c683tlr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tlr.values = true := by
  decide +kernel
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c683tll c683tlr (by decide +kernel) c683tll_closed c683tlr_closed
theorem c683trl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683trl.values = true := by
  decide +kernel
theorem c683trr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683trr.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c683trl c683trr (by decide +kernel) c683trl_closed c683trr_closed
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 14095669387
noncomputable def c684tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43f13330fcc00c4fc03030f000000c003300f0c
noncomputable def c684tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdc0f433d3fc7ff100f733d
noncomputable def c684tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c684tll c684tlr
noncomputable def c684trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333bccecfc8ff2ffc8cf2f3c80f230c8f32c3c83f2
noncomputable def c684trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03fcf38fceff3833f
noncomputable def c684tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c684trl c684trr
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c684t⟩
theorem c684tll_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tll.values = true := by
  decide +kernel
theorem c684tlr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tlr.values = true := by
  decide +kernel
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c684tll c684tlr (by decide +kernel) c684tll_closed c684tlr_closed
theorem c684trl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684trl.values = true := by
  decide +kernel
theorem c684trr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684trr.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c684trl c684trr (by decide +kernel) c684trl_closed c684trr_closed
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 14095669427
noncomputable def c685tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43f13ff3ffc00c7c3c33f3c000000c0030f3cfc
noncomputable def c685tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdc0f4c3d3fc7ff100f7c3d
noncomputable def c685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c685tll c685tlr
noncomputable def c685trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec33b3f23fcbff233cbcf230c80f2c3c83f2
noncomputable def c685trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff3f3bfcef3383cecf3803f
noncomputable def c685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c685trl c685trr
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c685t⟩
theorem c685tll_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tll.values = true := by
  decide +kernel
theorem c685tlr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tlr.values = true := by
  decide +kernel
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c685tll c685tlr (by decide +kernel) c685tll_closed c685tlr_closed
theorem c685trl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685trl.values = true := by
  decide +kernel
theorem c685trr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685trr.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c685trl c685trr (by decide +kernel) c685trl_closed c685trr_closed
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 14095669447
noncomputable def c686tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc7031f0c43f133f0ffc0000c0030f0031
noncomputable def c686tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd03f70fd00f703df0f4cfd
noncomputable def c686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c686tll c686tlr
noncomputable def c686trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c8cf230cbc3203cbcf2
noncomputable def c686trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3f3bfcef3383cecf3b03f
noncomputable def c686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c686trl c686trr
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c686t⟩
theorem c686tll_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tll.values = true := by
  decide +kernel
theorem c686tlr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tlr.values = true := by
  decide +kernel
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c686tll c686tlr (by decide +kernel) c686tll_closed c686tlr_closed
theorem c686trl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686trl.values = true := by
  decide +kernel
theorem c686trr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686trr.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c686trl c686trr (by decide +kernel) c686trl_closed c686trr_closed
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 14095669467
noncomputable def c687tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc40ff1c3fc4003100000303ccc0f30031
noncomputable def c687tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3f700fd0c3f7fff10ffc73ff13ffc400fd
noncomputable def c687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c687tll c687tlr
noncomputable def c687trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3803cec0f38c3f23c0c803f2c0fcbc3f2
noncomputable def c687trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ff00ff303fff3ce0cf3b33ce3cf3800ff
noncomputable def c687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246734) c687trl c687trr
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c687t⟩
theorem c687tll_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tll.values = true := by
  decide +kernel
theorem c687tlr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tlr.values = true := by
  decide +kernel
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c687tll c687tlr (by decide +kernel) c687tll_closed c687tlr_closed
theorem c687trl_closed : every (GhostNGram.checkLocal c687M c687S 2) c687trl.values = true := by
  decide +kernel
theorem c687trr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687trr.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246734) c687trl c687trr (by decide +kernel) c687trl_closed c687trr_closed
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 2) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 14095669527
noncomputable def c688tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff03fccff30fc3cf00fc33f3fc0cf00fc033000003000f000f00c3c
noncomputable def c688tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3dccf4f3dc0f7ff100f433dcfc7f310fc7331c0c43313cc4ff1
noncomputable def c688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c688tll c688tlr
noncomputable def c688trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2cfc8ff2f3cb0f233c83f23ccbffd30cb3fdc3f43fd3ff40f2
noncomputable def c688trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffccff03f0cfc0ffff3b3ce3f3bccec338cce0f3803f
noncomputable def c688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c688trl c688trr
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c688t⟩
theorem c688tll_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tll.values = true := by
  decide +kernel
theorem c688tlr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tlr.values = true := by
  decide +kernel
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c688tll c688tlr (by decide +kernel) c688tll_closed c688tlr_closed
theorem c688trl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688trl.values = true := by
  decide +kernel
theorem c688trr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688trr.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c688trl c688trr (by decide +kernel) c688trl_closed c688trr_closed
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 14095669547
noncomputable def c689tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f100c70310fc4cfc0000c0030f0ffc
noncomputable def c689tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40fdffc403dc0f70fd
noncomputable def c689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c689tll c689tlr
noncomputable def c689trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccecfc8ff2ffcbcf203cb0f233c83f2
noncomputable def c689trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffffce0f3b3ce3f3b03f
noncomputable def c689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c689trl c689trr
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c689t⟩
theorem c689tll_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tll.values = true := by
  decide +kernel
theorem c689tlr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tlr.values = true := by
  decide +kernel
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c689tll c689tlr (by decide +kernel) c689tll_closed c689tlr_closed
theorem c689trl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trl.values = true := by
  decide +kernel
theorem c689trr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trr.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c689trl c689trr (by decide +kernel) c689trl_closed c689trr_closed
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 14095669567
noncomputable def c690tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70310fc73f133f0ffc0000c0030f0031
noncomputable def c690tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ffdfff4c32c3f43fd00f703d03f73fd
noncomputable def c690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c690tll c690tlr
noncomputable def c690trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3380cec338ccecfc8ff233cbcf20fcbff2
noncomputable def c690trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03fcf38fceff3b03f
noncomputable def c690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c690trl c690trr
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c690t⟩
theorem c690tll_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tll.values = true := by
  decide +kernel
theorem c690tlr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tlr.values = true := by
  decide +kernel
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c690tll c690tlr (by decide +kernel) c690tll_closed c690tlr_closed
theorem c690trl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690trl.values = true := by
  decide +kernel
theorem c690trr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690trr.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c690trl c690trr (by decide +kernel) c690trl_closed c690trr_closed
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 14095669587
noncomputable def c691tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f100c70310fc4cfc0000c0030f0ffc
noncomputable def c691tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40fdffc403dc0f70fd
noncomputable def c691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c691tll c691tlr
noncomputable def c691trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccecfc8ff2ffcbcf203cb0f233c83f2
noncomputable def c691trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffffce0f3b3ce3f3b03f
noncomputable def c691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c691trl c691trr
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c691t⟩
theorem c691tll_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tll.values = true := by
  decide +kernel
theorem c691tlr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tlr.values = true := by
  decide +kernel
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c691tll c691tlr (by decide +kernel) c691tll_closed c691tlr_closed
theorem c691trl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691trl.values = true := by
  decide +kernel
theorem c691trr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691trr.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c691trl c691trr (by decide +kernel) c691trl_closed c691trr_closed
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 15375669207
noncomputable def c692tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dcfc4ff1ffc4c310000031c0c43f1
noncomputable def c692tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ffdfff43fdc3f4cfdf3f73fd
noncomputable def c692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c692tll c692tlr
noncomputable def c692trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cec338ccef33bff20fcb3f23fc80ce
noncomputable def c692trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3f3bfce00fc0ff
noncomputable def c692tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c692trl c692trr
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c692t⟩
theorem c692tll_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tll.values = true := by
  decide +kernel
theorem c692tlr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tlr.values = true := by
  decide +kernel
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c692tll c692tlr (by decide +kernel) c692tll_closed c692tlr_closed
theorem c692trl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692trl.values = true := by
  decide +kernel
theorem c692trr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692trr.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c692trl c692trr (by decide +kernel) c692trl_closed c692trr_closed
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 16719669207
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2fff4c32cff70fd0ff4ffdffc73f13fc703100000310fc40fd
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fffcec00c0ffcf3bcce0f38c0e3fcbff23338fce
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 17359669207
noncomputable def c694tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dcfc4ff1ffc70310000c0000c43f1
noncomputable def c694tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2fff4c3203cb3fd03f70fd0ff4ffd
noncomputable def c694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c694tll c694tlr
noncomputable def c694trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce3038ccef338ff2f3c83f2cfcbff2
noncomputable def c694trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3f3bfcec0cc0ff
noncomputable def c694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c694trl c694trr
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c694t⟩
theorem c694tll_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tll.values = true := by
  decide +kernel
theorem c694tlr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tlr.values = true := by
  decide +kernel
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c694tll c694tlr (by decide +kernel) c694tll_closed c694tlr_closed
theorem c694trl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694trl.values = true := by
  decide +kernel
theorem c694trr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694trr.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c694trl c694trr (by decide +kernel) c694trl_closed c694trr_closed
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 17999669207
noncomputable def c695tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c4c31000300000c7c31
noncomputable def c695tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbffd30cbc320ff73fdc3f4cfdf3f4ffd
noncomputable def c695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c695tll c695tlr
noncomputable def c695trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cfceff38c03f3383ce3fcbff2333b3ce
noncomputable def c695trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff30ffc3f03ffcff
noncomputable def c695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c695trl c695trr
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c695t⟩
theorem c695tll_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tll.values = true := by
  decide +kernel
theorem c695tlr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tlr.values = true := by
  decide +kernel
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c695tll c695tlr (by decide +kernel) c695tll_closed c695tlr_closed
theorem c695trl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695trl.values = true := by
  decide +kernel
theorem c695trr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695trr.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c695trl c695trr (by decide +kernel) c695trl_closed c695trr_closed
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 18639669207
noncomputable def c696tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4ff1ffc4c3dc0c43f10003c0000c73f1
noncomputable def c696tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff23ff7ffdc3f43fdcff4c32
noncomputable def c696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c696tll c696tlr
noncomputable def c696trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffce30cfc330f3b3cec338ccef338fce
noncomputable def c696trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff30ffc3f03ffcff
noncomputable def c696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c696trl c696trr
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c696t⟩
theorem c696tll_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tll.values = true := by
  decide +kernel
theorem c696tlr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tlr.values = true := by
  decide +kernel
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c696tll c696tlr (by decide +kernel) c696tll_closed c696tlr_closed
theorem c696trl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696trl.values = true := by
  decide +kernel
theorem c696trr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696trr.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c696trl c696trr (by decide +kernel) c696trl_closed c696trr_closed
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 20495669207
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c833d03f40310000cc03f003f1
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3fcfce03c83f2333b03f
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 21839669207
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8ffdfff43fd03f70fdcff4ff10fc73f133c400000c7031f3c7ff1
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fff3b00303ff3cef3383cef03b3f23fcbff23338fce
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 22479669207
noncomputable def c699tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c4cf10000c0000c7cf1
noncomputable def c699tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23ff7ffd30c83fdc0f40fdc3f73fd
noncomputable def c699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c699tll c699tlr
noncomputable def c699trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cceffcbc0e333b3f233cbcf20fc8ff2
noncomputable def c699trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff033cf38fceff3b03f
noncomputable def c699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c699trl c699trr
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c699t⟩
theorem c699tll_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tll.values = true := by
  decide +kernel
theorem c699tlr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tlr.values = true := by
  decide +kernel
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c699tll c699tlr (by decide +kernel) c699tll_closed c699tlr_closed
theorem c699trl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699trl.values = true := by
  decide +kernel
theorem c699trr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699trr.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c699trl c699trr (by decide +kernel) c699trl_closed c699trr_closed
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 23055669207
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff3f38ff2333b03f33c83fd30c83f1000003103f43f2
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 790069387
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff43f103f4cfd00c4c3100003000c30f31
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccce0f38fcef3c83f2f0c8f32fccbff2
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 15391669207
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f20c0cbf0323c3f40ff1003f7f0fd3cfc7f0f10cfc7f0310000000313c3c7f3f1
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcffff3f03cfcf33ffccfc3f3ffc0fff3ce3c0fc33ce3c33bf0ce3cf38333f
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 2) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 1318069287
noncomputable def c703tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22817c2800260d0007a5ab85c7c1e96ae17005980098340000000040270a0000100a42800004021998009834
noncomputable def c703tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb3800096e58520000b3440f825abcd183e096af344b380002cd100000025a54002a5abbcd7c3296aef373380002cd1
noncomputable def c703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 39481985) c703tll c703tlr
noncomputable def c703trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59812d5c20000d5dde58002812d99e7c3204b66ba70c800048a85200025b94000012d382000a000122a90c800048a
noncomputable def c703trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x83e004b68be1480000a2703e004b68bcb380000a277c2804b57080f835777e683e0d5ddf9b3380000a27
noncomputable def c703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2308948809154) c703trl c703trr
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3519725737701) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x25a96ac0048000), (unpackWindows 13 3 5 0x3e197c290ccc059c290cce059c20f801f07c1e003c0028000), c703t⟩
theorem c703tll_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tll.values = true := by
  decide +kernel
theorem c703tlr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tlr.values = true := by
  decide +kernel
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 39481985) c703tll c703tlr (by decide +kernel) c703tll_closed c703tlr_closed
theorem c703trl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703trl.values = true := by
  decide +kernel
theorem c703trr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703trr.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2308948809154) c703trl c703trr (by decide +kernel) c703trl_closed c703trr_closed
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 2) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3519725737701) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 2598069287
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc70ff1f3fc4fff1000c7003100000f0ccfc3300ff1
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f0cffb33fefcffb03f2c03f4303200fcbc3f2
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 2) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 8998069287
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffbc00f0c0cbf03200fc80ff1003f4003100000f0cc3c0c4f0fd
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 2) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 10278069287
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003fc00f00ff8f03200fc833fe0c3f40ff1003f4f0cc0000030cc000c43032
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 2) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 15398069287
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fdcc0c40ff1003f4f0cc0000030cccc3300031
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ff0ff833fe300fc03fe0c0c8f03200fc8c3fe
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 2) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 23078069287
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f20c0c8f0f203ff400fd0cff43ffd000c43fcc3ff3033cc00000f0cc3cf300ff1
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fffcfff30ffcc0fff03ffc3ff0fff833fe03ff83ff23cfc80ff23ffcbc03f
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 2) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 1318069487
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd3c0c7f03103fc7f0fc00003c0003c3f00031
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03cf3fefcff803f2fc3f43032fc0c833fe
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 2) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 2598069487
noncomputable def c710tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c4fffcffff000313cff3f3fc00000f0fc0cff03ffc
noncomputable def c710tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff7f3fdf3ff43ffdf0ff433fdf00f400fdf03f4f3fd
noncomputable def c710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c710tll c710tlr
noncomputable def c710trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffbf3f23ffcbfff2fc3c803f20c0cb30323c3c8f3f2
noncomputable def c710trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3cf3cffcf3cffcffc03cf0cf0fff8fffeffffbf0cf
noncomputable def c710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c710trl c710trr
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c710t⟩
theorem c710tll_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tll.values = true := by
  decide +kernel
theorem c710tlr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tlr.values = true := by
  decide +kernel
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c710tll c710tlr (by decide +kernel) c710tll_closed c710tlr_closed
theorem c710trl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trl.values = true := by
  decide +kernel
theorem c710trr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trr.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c710trl c710trr (by decide +kernel) c710trl_closed c710trr_closed
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 2) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 15398069487
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0fcf3fefcff803f20c0cbf0320cff8f0fd03fc400fd000c400003c3f3f0fcfc0c7f0fd
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 2) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 16678069487
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f3cffbf3fe00fc83032fc0c833fe3c3f40ff1003f7f0fc00000f0fc000c7f0fd
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 2) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 20518069487
noncomputable def c713t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f0c0c803f20cff80ff100000f0fc000c400fd
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c713t⟩
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 2) c713t.values = true := by
  decide +kernel
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 21798069487
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fc303200fc833fe03fc400fd00000f0fc000c4f0fd
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 2) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 1327669227
noncomputable def c715tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c43cccf30031c0300cc000300000330cc
noncomputable def c715tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4ff1f0c43f1cfc7ff1
noncomputable def c715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c715tll c715tlr
noncomputable def c715trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fb3f23fcbff230cbc32cff4ffdfff43f2
noncomputable def c715trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fffe0ffb3fe3ffbc0f
noncomputable def c715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c715trl c715trr
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c715t⟩
theorem c715tll_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tll.values = true := by
  decide +kernel
theorem c715tlr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tlr.values = true := by
  decide +kernel
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c715tll c715tlr (by decide +kernel) c715tll_closed c715tlr_closed
theorem c715trl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715trl.values = true := by
  decide +kernel
theorem c715trr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715trr.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c715trl c715trr (by decide +kernel) c715trl_closed c715trr_closed
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 1327669247
noncomputable def c716tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc703130c7c31c3333cc0003000c030031
noncomputable def c716tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fd3fc7ff100f70fd
noncomputable def c716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c716tll c716tlr
noncomputable def c716trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fb3f23fcbff203cb0f2fff4c32f0c83f2
noncomputable def c716trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fffe0ffb3fe3ffbc0f
noncomputable def c716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c716trl c716trr
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c716t⟩
theorem c716tll_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tll.values = true := by
  decide +kernel
theorem c716tlr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tlr.values = true := by
  decide +kernel
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c716tll c716tlr (by decide +kernel) c716tll_closed c716tlr_closed
theorem c716trl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716trl.values = true := by
  decide +kernel
theorem c716trr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716trr.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c716trl c716trr (by decide +kernel) c716trl_closed c716trr_closed
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 1327669327
noncomputable def c717tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc330ccc3033c0c0333003c00c000003000f003f00
noncomputable def c717tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f403d30f7c3d3cc7f3100c4c31f0c43f1
noncomputable def c717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c717tll c717tlr
noncomputable def c717trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfef3c83f2ffc8f32fcc8c323ff7ffdf0c80f2
noncomputable def c717trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf303fc0f0ff8ffefff8f0f
noncomputable def c717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c717trl c717trr
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c717t⟩
theorem c717tll_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tll.values = true := by
  decide +kernel
theorem c717tlr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tlr.values = true := by
  decide +kernel
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c717tll c717tlr (by decide +kernel) c717tll_closed c717tlr_closed
theorem c717trl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717trl.values = true := by
  decide +kernel
theorem c717trr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717trr.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c717trl c717trr (by decide +kernel) c717trl_closed c717trr_closed
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part063
