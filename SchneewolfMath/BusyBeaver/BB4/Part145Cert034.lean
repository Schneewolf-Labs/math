import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2775M : Machine 4 := unpackMachine4 8130292477
noncomputable def c2775tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccc0f30fcc3c3000c303030c0330
noncomputable def c2775tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1fc300f1c3c730c3033c0c0c30f0c
noncomputable def c2775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c2775tll c2775tlr
noncomputable def c2775trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c334ccdf33730d003700d0c340cd
noncomputable def c2775trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f3c0ccc3303f0f20ccb33203c8c03
noncomputable def c2775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2775trl c2775trr
noncomputable def c2775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2775tl c2775tr
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2775t⟩
theorem c2775tll_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tll.values = true := by
  decide +kernel
theorem c2775tlr_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tlr.values = true := by
  decide +kernel
theorem c2775tl_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c2775tll c2775tlr (by decide +kernel) c2775tll_closed c2775tlr_closed
theorem c2775trl_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775trl.values = true := by
  decide +kernel
theorem c2775trr_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775trr.values = true := by
  decide +kernel
theorem c2775tr_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2775trl c2775trr (by decide +kernel) c2775trl_closed c2775trr_closed
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2775tl c2775tr (by decide +kernel) c2775tl_closed c2775tr_closed
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 9410292477
noncomputable def c2776tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c2776tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4f0cf03030ccc33f0c
noncomputable def c2776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2776tll c2776tlr
noncomputable def c2776trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd333730d003700d0c340cd
noncomputable def c2776trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3ccc3303cc03ccc80f2c3c8f03
noncomputable def c2776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2776trl c2776trr
noncomputable def c2776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2776tl c2776tr
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2776t⟩
theorem c2776tll_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776tll.values = true := by
  decide +kernel
theorem c2776tlr_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776tlr.values = true := by
  decide +kernel
theorem c2776tl_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2776tll c2776tlr (by decide +kernel) c2776tll_closed c2776tlr_closed
theorem c2776trl_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776trl.values = true := by
  decide +kernel
theorem c2776trr_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776trr.values = true := by
  decide +kernel
theorem c2776tr_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2776trl c2776trr (by decide +kernel) c2776trl_closed c2776trr_closed
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2776tl c2776tr (by decide +kernel) c2776tl_closed c2776tr_closed
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 11970292477
noncomputable def c2777tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cfcc000cc030330ccc0c3000c3030f0c0f30
noncomputable def c2777tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c400d03c70f133c703130c7f0ccc30f0c00c7c31
noncomputable def c2777tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2777tll c2777tlr
noncomputable def c2777trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f334032c0c80cdc33430d3037c0dcc34ccd
noncomputable def c2777trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3ccc3003f00f300fc03c3c8003c00cf03
noncomputable def c2777tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2777trl c2777trr
noncomputable def c2777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2777tl c2777tr
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2777t⟩
theorem c2777tll_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tll.values = true := by
  decide +kernel
theorem c2777tlr_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tlr.values = true := by
  decide +kernel
theorem c2777tl_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2777tll c2777tlr (by decide +kernel) c2777tll_closed c2777tlr_closed
theorem c2777trl_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777trl.values = true := by
  decide +kernel
theorem c2777trr_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777trr.values = true := by
  decide +kernel
theorem c2777tr_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2777trl c2777trr (by decide +kernel) c2777trl_closed c2777trr_closed
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2777tl c2777tr (by decide +kernel) c2777tl_closed c2777tr_closed
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 14530292477
noncomputable def c2778tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33000cc3033030cc0f030000c03030cc0c3f030
noncomputable def c2778tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030c0c030f00c00c30f0f0cccc0f330fccc0fcf0
noncomputable def c2778tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13104) c2778tlll c2778tllr
noncomputable def c2778tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0c03c330f0c33c30f30cf0c30330cccc33f30c
noncomputable def c2778tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf10f3c73cf13f3c4ccf1c03c40cf1c33c7ccf1
noncomputable def c2778tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2778tlrl c2778tlrr
noncomputable def c2778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c2778tll c2778tlr
noncomputable def c2778trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cd0c33730cd3c334c0cdf003400cdc0337c0cd
noncomputable def c2778trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cd3f337fccd0cf343ccdc3334cccdf33373ccd
noncomputable def c2778trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2778trll c2778trlr
noncomputable def c2778trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf2033cb0cf2333c8c0f2f00c800f2c03cbc0f2
noncomputable def c2778trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ff333f0c3ff303fc0fcb30030c0fc333f
noncomputable def c2778trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2778trrl c2778trrr
noncomputable def c2778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2778trl c2778trr
noncomputable def c2778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2778tl c2778tr
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2778t⟩
theorem c2778tlll_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tlll.values = true := by
  decide +kernel
theorem c2778tllr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tllr.values = true := by
  decide +kernel
theorem c2778tll_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13104) c2778tlll c2778tllr (by decide +kernel) c2778tlll_closed c2778tllr_closed
theorem c2778tlrl_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tlrl.values = true := by
  decide +kernel
theorem c2778tlrr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tlrr.values = true := by
  decide +kernel
theorem c2778tlr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2778tlrl c2778tlrr (by decide +kernel) c2778tlrl_closed c2778tlrr_closed
theorem c2778tl_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c2778tll c2778tlr (by decide +kernel) c2778tll_closed c2778tlr_closed
theorem c2778trll_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trll.values = true := by
  decide +kernel
theorem c2778trlr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trlr.values = true := by
  decide +kernel
theorem c2778trl_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2778trll c2778trlr (by decide +kernel) c2778trll_closed c2778trlr_closed
theorem c2778trrl_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trrl.values = true := by
  decide +kernel
theorem c2778trrr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trrr.values = true := by
  decide +kernel
theorem c2778trr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2778trrl c2778trrr (by decide +kernel) c2778trrl_closed c2778trrr_closed
theorem c2778tr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2778trl c2778trr (by decide +kernel) c2778trl_closed c2778trr_closed
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2778tl c2778tr (by decide +kernel) c2778tl_closed c2778tr_closed
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 15810292477
noncomputable def c2779tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc00330c0cc0f030000c03030cc0c3f030
noncomputable def c2779tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c33f00c00c33f3300ccc333303ccc0300c
noncomputable def c2779tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246576) c2779tlll c2779tllr
noncomputable def c2779tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c43cf1cf3c4ccf1033c70cf1f33c700f13c0c400f13cc33c30c0cc33330cfcc30f0f1
noncomputable def c2779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c2779tll c2779tlr
noncomputable def c2779trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf337cccd0f3370ccdfc3340ccd3333730cdf033430cdc0334c00df003400cd30334f0cd
noncomputable def c2779trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccff303f0ccff3003333cbccf20c0fc0cf2303cbc0f2003cbfccd300cbc032c03cb0cf2
noncomputable def c2779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2779trl c2779trr
noncomputable def c2779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c2779tl c2779tr
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2779t⟩
theorem c2779tlll_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779tlll.values = true := by
  decide +kernel
theorem c2779tllr_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779tllr.values = true := by
  decide +kernel
theorem c2779tll_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246576) c2779tlll c2779tllr (by decide +kernel) c2779tlll_closed c2779tllr_closed
theorem c2779tlr_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779tlr.values = true := by
  decide +kernel
theorem c2779tl_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c2779tll c2779tlr (by decide +kernel) c2779tll_closed c2779tlr_closed
theorem c2779trl_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779trl.values = true := by
  decide +kernel
theorem c2779trr_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779trr.values = true := by
  decide +kernel
theorem c2779tr_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2779trl c2779trr (by decide +kernel) c2779trl_closed c2779trr_closed
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c2779tl c2779tr (by decide +kernel) c2779tl_closed c2779tr_closed
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 17090292477
noncomputable def c2780tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cfcc000cc030330ccc0c3000c3030f0c0f30
noncomputable def c2780tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03430d003700d30370f133c7f0ccc30f0c03c7cf1
noncomputable def c2780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2780tll c2780tlr
noncomputable def c2780trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccbf32c0cbc320cc8ccdf3340cd3c37f0dc334032
noncomputable def c2780trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff30cc3ff0fcf03fc0cc03c3cbcf2f00ccc3
noncomputable def c2780tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2780trl c2780trr
noncomputable def c2780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2780tl c2780tr
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2780t⟩
theorem c2780tll_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tll.values = true := by
  decide +kernel
theorem c2780tlr_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tlr.values = true := by
  decide +kernel
theorem c2780tl_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2780tll c2780tlr (by decide +kernel) c2780tll_closed c2780tlr_closed
theorem c2780trl_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780trl.values = true := by
  decide +kernel
theorem c2780trr_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780trr.values = true := by
  decide +kernel
theorem c2780tr_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2780trl c2780trr (by decide +kernel) c2780trl_closed c2780trr_closed
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2780tl c2780tr (by decide +kernel) c2780tl_closed c2780tr_closed
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 18370292477
noncomputable def c2781tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3030f30fcc000cf0c033000c303030c3330
noncomputable def c2781tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d3034cf1f3c400dfc300f10c3330c3c330f1
noncomputable def c2781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c2781tll c2781tlr
noncomputable def c2781trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320cc8ccdf334032fc340cd0c3730d3c370cd
noncomputable def c2781trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccc3f30cc3ff00cf0303cb0f2300ff03
noncomputable def c2781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2781trl c2781trr
noncomputable def c2781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2781tl c2781tr
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2781t⟩
theorem c2781tll_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tll.values = true := by
  decide +kernel
theorem c2781tlr_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tlr.values = true := by
  decide +kernel
theorem c2781tl_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c2781tll c2781tlr (by decide +kernel) c2781tll_closed c2781tlr_closed
theorem c2781trl_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781trl.values = true := by
  decide +kernel
theorem c2781trr_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781trr.values = true := by
  decide +kernel
theorem c2781tr_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2781trl c2781trr (by decide +kernel) c2781trl_closed c2781trr_closed
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2781tl c2781tr (by decide +kernel) c2781tl_closed c2781tr_closed
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 22210292477
noncomputable def c2782tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c2782tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4f0cf03030ccc33f0c
noncomputable def c2782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2782tll c2782tlr
noncomputable def c2782trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd333730d003700d0c340cd
noncomputable def c2782trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfccc330fcc03ccc80f2c3c8f03
noncomputable def c2782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2782trl c2782trr
noncomputable def c2782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2782tl c2782tr
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2782t⟩
theorem c2782tll_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tll.values = true := by
  decide +kernel
theorem c2782tlr_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tlr.values = true := by
  decide +kernel
theorem c2782tl_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2782tll c2782tlr (by decide +kernel) c2782tll_closed c2782tlr_closed
theorem c2782trl_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782trl.values = true := by
  decide +kernel
theorem c2782trr_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782trr.values = true := by
  decide +kernel
theorem c2782tr_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2782trl c2782trr (by decide +kernel) c2782trl_closed c2782trr_closed
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2782tl c2782tr (by decide +kernel) c2782tl_closed c2782tr_closed
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 24770292477
noncomputable def c2783tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03300c3033ff0f3c0ff00033f30ccc0f30f0c0030c0c0c300cc0cf0
noncomputable def c2783tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330dc03430df3c70f133c400dfcc73313cc7f0ccc30f0c0cc40f1
noncomputable def c2783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2783tll c2783tlr
noncomputable def c2783trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc80f2c3c833200cb032ccc8fcd0f373cd3337f0d03370cdf337fcd
noncomputable def c2783trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fff3ffc3fcf3f03fccffff0f3c33f0ccc3300cf030f0cc3f
noncomputable def c2783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2783trl c2783trr
noncomputable def c2783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2783tl c2783tr
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2783t⟩
theorem c2783tll_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tll.values = true := by
  decide +kernel
theorem c2783tlr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tlr.values = true := by
  decide +kernel
theorem c2783tl_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2783tll c2783tlr (by decide +kernel) c2783tll_closed c2783tlr_closed
theorem c2783trl_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783trl.values = true := by
  decide +kernel
theorem c2783trr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783trr.values = true := by
  decide +kernel
theorem c2783tr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2783trl c2783trr (by decide +kernel) c2783trl_closed c2783trr_closed
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2783tl c2783tr (by decide +kernel) c2783tl_closed c2783tr_closed
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 456708477
noncomputable def c2784tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x340031030c400f10ccc0300c000c030300f0c03c0c
noncomputable def c2784tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3230c3400cd033343c0d0c0340c0d33034030d
noncomputable def c2784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2784tll c2784tlr
noncomputable def c2784trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c000e0c00f30030f0c803320c0c80c32330c8c332
noncomputable def c2784trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc30c30f30c30f30f3303cf00cfc030cc0cf303
noncomputable def c2784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c2784trl c2784trr
noncomputable def c2784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2784tl c2784tr
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c2784t⟩
theorem c2784tll_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784tll.values = true := by
  decide +kernel
theorem c2784tlr_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784tlr.values = true := by
  decide +kernel
theorem c2784tl_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2784tll c2784tlr (by decide +kernel) c2784tll_closed c2784tlr_closed
theorem c2784trl_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784trl.values = true := by
  decide +kernel
theorem c2784trr_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784trr.values = true := by
  decide +kernel
theorem c2784tr_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c2784trl c2784trr (by decide +kernel) c2784trl_closed c2784trr_closed
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2784tl c2784tr (by decide +kernel) c2784tl_closed c2784tr_closed
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 469508477
noncomputable def c2785t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c30320003b300330034300d000c0300c003c4c032
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2785t⟩
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785t.values = true := by
  decide +kernel
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 479108477
noncomputable def c2786tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00d000c400f100034300c000c030300f0c03c0c
noncomputable def c2786tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c800cd000c8030d03034cc0d0f034c30d
noncomputable def c2786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c2786tll c2786tlr
noncomputable def c2786trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330030003800030c00c0332030c8cc320f0c8c332
noncomputable def c2786trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30cf3030c30c33030f00f3c033f00f3303
noncomputable def c2786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c2786trl c2786trr
noncomputable def c2786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2786tl c2786tr
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2786t⟩
theorem c2786tll_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786tll.values = true := by
  decide +kernel
theorem c2786tlr_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786tlr.values = true := by
  decide +kernel
theorem c2786tl_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c2786tll c2786tlr (by decide +kernel) c2786tll_closed c2786tlr_closed
theorem c2786trl_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786trl.values = true := by
  decide +kernel
theorem c2786trr_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786trr.values = true := by
  decide +kernel
theorem c2786tr_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c2786trl c2786trr (by decide +kernel) c2786trl_closed c2786trr_closed
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2786tl c2786tr (by decide +kernel) c2786tl_closed c2786tr_closed
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 488708477
noncomputable def c2787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd3037c0d0034cf1f3c700d03c4c31f0c4c0c00c3c30f0330f1
noncomputable def c2787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc033cf833eccfbf3e30f803ec0f8c3200cb032f0cbc3e
noncomputable def c2787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2787tl c2787tr
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2787t⟩
theorem c2787tl_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tl.values = true := by
  decide +kernel
theorem c2787tr_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tr.values = true := by
  decide +kernel
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2787tl c2787tr (by decide +kernel) c2787tl_closed c2787tr_closed
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 501508477
noncomputable def c2788tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd0c33000f100fc4300c000c000f00c3c03c0c
noncomputable def c2788tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03233c3403cd000c83c0d0c0340c0d330340f0d
noncomputable def c2788tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2788tll c2788tlr
noncomputable def c2788trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003000f8c03e330f80f32030c8cc320f0c8cf32
noncomputable def c2788trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c3cfc0cff030cf0cfc033c00c3c03cf00c3f03
noncomputable def c2788tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c2788trl c2788trr
noncomputable def c2788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2788tl c2788tr
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c2788t⟩
theorem c2788tll_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tll.values = true := by
  decide +kernel
theorem c2788tlr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tlr.values = true := by
  decide +kernel
theorem c2788tl_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2788tll c2788tlr (by decide +kernel) c2788tll_closed c2788tlr_closed
theorem c2788trl_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788trl.values = true := by
  decide +kernel
theorem c2788trr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788trr.values = true := by
  decide +kernel
theorem c2788tr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c2788trl c2788trr (by decide +kernel) c2788trl_closed c2788trr_closed
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2788tl c2788tr (by decide +kernel) c2788tl_closed c2788tr_closed
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 504708477
noncomputable def c2789t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c3032000fb300330034300d000c0300c003c4c032
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2789t⟩
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789t.values = true := by
  decide +kernel
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 511108477
noncomputable def c2790tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d003c4000d300343c0c000c030f00c0300331
noncomputable def c2790tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c80032300c8cf0d330343c0d03c3403cd
noncomputable def c2790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c2790tll c2790tlr
noncomputable def c2790trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00c3003cc00ccf32330c83c3203cc8003e
noncomputable def c2790trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0c00c30cf0f3f03cf00cfc030fc0cff03
noncomputable def c2790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c2790trl c2790trr
noncomputable def c2790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c2790tl c2790tr
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c2790t⟩
theorem c2790tll_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790tll.values = true := by
  decide +kernel
theorem c2790tlr_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790tlr.values = true := by
  decide +kernel
theorem c2790tl_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c2790tll c2790tlr (by decide +kernel) c2790tll_closed c2790tlr_closed
theorem c2790trl_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790trl.values = true := by
  decide +kernel
theorem c2790trr_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790trr.values = true := by
  decide +kernel
theorem c2790tr_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c2790trl c2790trr (by decide +kernel) c2790trl_closed c2790trr_closed
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c2790tl c2790tr (by decide +kernel) c2790tl_closed c2790tr_closed
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 450316477
noncomputable def c2791t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c3003cc00cc032003340ccd0000c000d030c400f10c03000300c0c03330000c4c00d
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2791t⟩
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 2) c2791t.values = true := by
  decide +kernel
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 453572477
noncomputable def c2792tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c2792tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cf30fccff33ccc30300cc33303cc
noncomputable def c2792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c2792tll c2792tlr
noncomputable def c2792trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc0f43fdcff7ff10fc73f13fc403d
noncomputable def c2792trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c3383cecf3b00e00cb03200380ce
noncomputable def c2792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2792trl c2792trr
noncomputable def c2792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2792tl c2792tr
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2792t⟩
theorem c2792tll_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tll.values = true := by
  decide +kernel
theorem c2792tlr_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tlr.values = true := by
  decide +kernel
theorem c2792tl_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c2792tll c2792tlr (by decide +kernel) c2792tll_closed c2792tlr_closed
theorem c2792trl_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792trl.values = true := by
  decide +kernel
theorem c2792trr_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792trr.values = true := by
  decide +kernel
theorem c2792tr_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2792trl c2792trr (by decide +kernel) c2792trl_closed c2792trr_closed
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2792tl c2792tr (by decide +kernel) c2792tl_closed c2792tr_closed
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 456772477
noncomputable def c2793tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c0c3003c0cf0
noncomputable def c2793tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13f33fcc00c43cc3030cccf3333cc
noncomputable def c2793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c2793tll c2793tlr
noncomputable def c2793trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc0f40fdc3f7ff10fc73f13fc403d
noncomputable def c2793trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c3383cecf3b00e3ff7ffdc0c80ce
noncomputable def c2793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2793trl c2793trr
noncomputable def c2793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2793tl c2793tr
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2793t⟩
theorem c2793tll_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tll.values = true := by
  decide +kernel
theorem c2793tlr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tlr.values = true := by
  decide +kernel
theorem c2793tl_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c2793tll c2793tlr (by decide +kernel) c2793tll_closed c2793tlr_closed
theorem c2793trl_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793trl.values = true := by
  decide +kernel
theorem c2793trr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793trr.values = true := by
  decide +kernel
theorem c2793tr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2793trl c2793trr (by decide +kernel) c2793trl_closed c2793trr_closed
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2793tl c2793tr (by decide +kernel) c2793tl_closed c2793tr_closed
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 459972477
noncomputable def c2794tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c2794tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c73cc3333ccc0f30fcc
noncomputable def c2794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2794tll c2794tlr
noncomputable def c2794trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff403dcfc4ff1ffc703d
noncomputable def c2794trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3cecf380cec0c800ec03b0ce
noncomputable def c2794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2794trl c2794trr
noncomputable def c2794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2794tl c2794tr
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2794t⟩
theorem c2794tll_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tll.values = true := by
  decide +kernel
theorem c2794tlr_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tlr.values = true := by
  decide +kernel
theorem c2794tl_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2794tll c2794tlr (by decide +kernel) c2794tll_closed c2794tlr_closed
theorem c2794trl_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794trl.values = true := by
  decide +kernel
theorem c2794trr_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794trr.values = true := by
  decide +kernel
theorem c2794tr_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2794trl c2794trr (by decide +kernel) c2794trl_closed c2794trr_closed
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2794tl c2794tr (by decide +kernel) c2794tl_closed c2794tr_closed
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 469572477
noncomputable def c2795tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4300c0cf303fcc0c3c003f0000c033300fcc00ff0
noncomputable def c2795tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300333338c3ce33f38c032300f40cfd00ff4c0ce
noncomputable def c2795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2795tl c2795tr
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2795t⟩
theorem c2795tl_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tl.values = true := by
  decide +kernel
theorem c2795tr_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tr.values = true := by
  decide +kernel
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2795tl c2795tr (by decide +kernel) c2795tl_closed c2795tr_closed
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 472772477
noncomputable def c2796tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030303f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c2796tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc7c310cc73313f33fccf3303cccf30c31
noncomputable def c2796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2796tll c2796tlr
noncomputable def c2796trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f403dc0f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c2796trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0ce0f3b3cec0cb00ecff4ffdfff40ce
noncomputable def c2796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2796trl c2796trr
noncomputable def c2796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2796tl c2796tr
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2796t⟩
theorem c2796tll_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tll.values = true := by
  decide +kernel
theorem c2796tlr_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tlr.values = true := by
  decide +kernel
theorem c2796tl_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2796tll c2796tlr (by decide +kernel) c2796tll_closed c2796tlr_closed
theorem c2796trl_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796trl.values = true := by
  decide +kernel
theorem c2796trr_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796trr.values = true := by
  decide +kernel
theorem c2796tr_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2796trl c2796trr (by decide +kernel) c2796trl_closed c2796trr_closed
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2796tl c2796tr (by decide +kernel) c2796tl_closed c2796tr_closed
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 475972477
noncomputable def c2797tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330300c0f0303cf0000c000f00c3c00ff0
noncomputable def c2797tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf403f103fc43fcc033303ccc0cf3000f1
noncomputable def c2797tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c2797tlll c2797tllr
noncomputable def c2797tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc8cc320f0c83032000c8c032030c83f3d0ccf4cf3d0f0f4303d030f4cc3d30cf403fd
noncomputable def c2797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2797tll c2797tlr
noncomputable def c2797trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c38cc0e00c38c00e33cc83f32000380c0e
noncomputable def c2797trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00c3003cc00cc3ce33c38c0ce33338cfce
noncomputable def c2797trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c2797trll c2797trlr
noncomputable def c2797trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff0cf3c3cff0cfcc33c30f3cc3ccf0cff030fc0f3f03ccc0f3c033f00c33033cc0f30c3
noncomputable def c2797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c2797trl c2797trr
noncomputable def c2797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2797tl c2797tr
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2797t⟩
theorem c2797tlll_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tlll.values = true := by
  decide +kernel
theorem c2797tllr_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tllr.values = true := by
  decide +kernel
theorem c2797tll_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c2797tlll c2797tllr (by decide +kernel) c2797tlll_closed c2797tllr_closed
theorem c2797tlr_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tlr.values = true := by
  decide +kernel
theorem c2797tl_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2797tll c2797tlr (by decide +kernel) c2797tll_closed c2797tlr_closed
theorem c2797trll_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797trll.values = true := by
  decide +kernel
theorem c2797trlr_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797trlr.values = true := by
  decide +kernel
theorem c2797trl_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c2797trll c2797trlr (by decide +kernel) c2797trll_closed c2797trlr_closed
theorem c2797trr_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797trr.values = true := by
  decide +kernel
theorem c2797tr_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c2797trl c2797trr (by decide +kernel) c2797trl_closed c2797trr_closed
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2797tl c2797tr (by decide +kernel) c2797tl_closed c2797tr_closed
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 479172477
noncomputable def c2798tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cc0ff303c0c0c3303ccc0f3c00ff0000c000f00c3c0300c
noncomputable def c2798tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8c33d33cf403fd300f40c3d00fc40ff1000f4cc3d
noncomputable def c2798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2798tll c2798tlr
noncomputable def c2798trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfce0c00cc0ce33338c3ce33038c30e30cc8cf3230038cf0e
noncomputable def c2798trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0f30c3cf30f33c3ccc0c3f030f00f3c030cc0f3f03
noncomputable def c2798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c2798trl c2798trr
noncomputable def c2798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c2798tl c2798tr
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2798t⟩
theorem c2798tll_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798tll.values = true := by
  decide +kernel
theorem c2798tlr_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798tlr.values = true := by
  decide +kernel
theorem c2798tl_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2798tll c2798tlr (by decide +kernel) c2798tll_closed c2798tlr_closed
theorem c2798trl_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798trl.values = true := by
  decide +kernel
theorem c2798trr_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798trr.values = true := by
  decide +kernel
theorem c2798tr_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c2798trl c2798trr (by decide +kernel) c2798trl_closed c2798trr_closed
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c2798tl c2798tr (by decide +kernel) c2798tl_closed c2798tr_closed
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 485572477
noncomputable def c2799tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c0c3003c0cf0
noncomputable def c2799tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c43cc3030cccf3333cc
noncomputable def c2799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c2799tll c2799tlr
noncomputable def c2799trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff403dcfc4ff1ffc703d
noncomputable def c2799trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fefff7032c0fb0fe
noncomputable def c2799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2799trl c2799trr
noncomputable def c2799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2799tl c2799tr
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2799t⟩
theorem c2799tll_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tll.values = true := by
  decide +kernel
theorem c2799tlr_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tlr.values = true := by
  decide +kernel
theorem c2799tl_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c2799tll c2799tlr (by decide +kernel) c2799tll_closed c2799tlr_closed
theorem c2799trl_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799trl.values = true := by
  decide +kernel
theorem c2799trr_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799trr.values = true := by
  decide +kernel
theorem c2799tr_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2799trl c2799trr (by decide +kernel) c2799trl_closed c2799trr_closed
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2799tl c2799tr (by decide +kernel) c2799tl_closed c2799tr_closed
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 488772477
noncomputable def c2800tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c2800tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4fccff30c31f3303cc03330cc33333cc
noncomputable def c2800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2800tll c2800tlr
noncomputable def c2800trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4c3d33f7cfdffc403d0fc73f13fc703d
noncomputable def c2800trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0fe0ffb3fe00fb03e3ff7ffdc0c80fe
noncomputable def c2800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2800trl c2800trr
noncomputable def c2800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2800tl c2800tr
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2800t⟩
theorem c2800tll_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tll.values = true := by
  decide +kernel
theorem c2800tlr_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tlr.values = true := by
  decide +kernel
theorem c2800tl_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2800tll c2800tlr (by decide +kernel) c2800tll_closed c2800tlr_closed
theorem c2800trl_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800trl.values = true := by
  decide +kernel
theorem c2800trr_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800trr.values = true := by
  decide +kernel
theorem c2800tr_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2800trl c2800trr (by decide +kernel) c2800trl_closed c2800trr_closed
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2800tl c2800tr (by decide +kernel) c2800tl_closed c2800tr_closed
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 491972477
noncomputable def c2801tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330cc3fc3ff03033cf00fc30f000c00f033c33f0
noncomputable def c2801tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f13f33fccf3303cccf300f1
noncomputable def c2801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2801tll c2801tlr
noncomputable def c2801trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ec0c8c32f0cb3fd3ff7c3dc0f4c3d0ff7ffd
noncomputable def c2801trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00f3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c2801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2801trl c2801trr
noncomputable def c2801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2801tl c2801tr
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2801t⟩
theorem c2801tll_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tll.values = true := by
  decide +kernel
theorem c2801tlr_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tlr.values = true := by
  decide +kernel
theorem c2801tl_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2801tll c2801tlr (by decide +kernel) c2801tll_closed c2801tlr_closed
theorem c2801trl_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801trl.values = true := by
  decide +kernel
theorem c2801trr_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801trr.values = true := by
  decide +kernel
theorem c2801tr_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2801trl c2801trr (by decide +kernel) c2801trl_closed c2801trr_closed
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2801tl c2801tr (by decide +kernel) c2801tl_closed c2801tr_closed
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 501572477
noncomputable def c2802tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0cf000c00f0c3c3cf0
noncomputable def c2802tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff303cc3030cccf3333cc
noncomputable def c2802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c2802tll c2802tlr
noncomputable def c2802trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff703d0ff7ff10fc73f13fc403d
noncomputable def c2802trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fefff7032c0fb0fe
noncomputable def c2802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2802trl c2802trr
noncomputable def c2802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2802tl c2802tr
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2802t⟩
theorem c2802tll_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tll.values = true := by
  decide +kernel
theorem c2802tlr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tlr.values = true := by
  decide +kernel
theorem c2802tl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c2802tll c2802tlr (by decide +kernel) c2802tll_closed c2802tlr_closed
theorem c2802trl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802trl.values = true := by
  decide +kernel
theorem c2802trr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802trr.values = true := by
  decide +kernel
theorem c2802tr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2802trl c2802trr (by decide +kernel) c2802trl_closed c2802trr_closed
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2802tl c2802tr (by decide +kernel) c2802tl_closed c2802tr_closed
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 504772477
noncomputable def c2803tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c2803tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c43ccf030cccf3333cc
noncomputable def c2803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2803tll c2803tlr
noncomputable def c2803trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd00f703d0ff4ff1f3c43f1cfc7ff1
noncomputable def c2803trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fefff7032c0fb0fe
noncomputable def c2803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2803trl c2803trr
noncomputable def c2803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2803tl c2803tr
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2803t⟩
theorem c2803tll_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tll.values = true := by
  decide +kernel
theorem c2803tlr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tlr.values = true := by
  decide +kernel
theorem c2803tl_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2803tll c2803tlr (by decide +kernel) c2803tll_closed c2803tlr_closed
theorem c2803trl_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803trl.values = true := by
  decide +kernel
theorem c2803trr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803trr.values = true := by
  decide +kernel
theorem c2803tr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2803trl c2803trr (by decide +kernel) c2803trl_closed c2803trr_closed
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2803tl c2803tr (by decide +kernel) c2803tl_closed c2803tr_closed
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 511172477
noncomputable def c2804tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f4033d00fc43fcc003c40ff10f330300c0c3300cf0000c030f003fc033cc
noncomputable def c2804tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c3fc30c30ccffecc00c3cc3333f8cf3e303f8c03e00ff4c03230cf8c3fe
noncomputable def c2804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c2804tl c2804tr
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2804t⟩
theorem c2804tl_closed : every (GhostNGram.checkLocal c2804M c2804S 2) c2804tl.values = true := by
  decide +kernel
theorem c2804tr_closed : every (GhostNGram.checkLocal c2804M c2804S 2) c2804tr.values = true := by
  decide +kernel
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 2) c2804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c2804tl c2804tr (by decide +kernel) c2804tl_closed c2804tr_closed
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 450380477
noncomputable def c2805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032300fcf100f703d03c70f100c0c0cf030cf1
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2805t⟩
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  decide +kernel
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 1730388477
noncomputable def c2806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc3c4cf1f3c7c0c00c303030300f1
noncomputable def c2806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303ccf2c0c80f2c3cbcf2
noncomputable def c2806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2806tl c2806tr
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2806t⟩
theorem c2806tl_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tl.values = true := by
  decide +kernel
theorem c2806tr_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tr.values = true := by
  decide +kernel
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2806tl c2806tr (by decide +kernel) c2806tl_closed c2806tr_closed
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 3010388477
noncomputable def c2807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f2c0f40fdc3f40f1c3c4c0c00c0c30c0c403d
noncomputable def c2807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc03303fc0fcfc8ff233cbcf20fcbff2
noncomputable def c2807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2807tl c2807tr
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2807t⟩
theorem c2807tl_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tl.values = true := by
  decide +kernel
theorem c2807tr_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tr.values = true := by
  decide +kernel
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2807tl c2807tr (by decide +kernel) c2807tl_closed c2807tr_closed
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 4290388477
noncomputable def c2808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c03c0c803dc0f40f100c0c0cc3c40f2
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2808t⟩
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  decide +kernel
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 8130388477
noncomputable def c2809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303f0f2c0c80f233cb03dc3c403d3030030003300c03c4032
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2809t⟩
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  decide +kernel
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 11970388477
noncomputable def c2810tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f2330c8c332003f4cc3d30cf4c032003c43c0c000c43c30000c030300c030c03d
noncomputable def c2810tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf00c3cf30f0f03c300f3c03cfc0fcc30f3c03ccc0f300300fc800030300c000f
noncomputable def c2810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2810tl c2810tr
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2810t⟩
theorem c2810tl_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810tl.values = true := by
  decide +kernel
theorem c2810tr_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810tr.values = true := by
  decide +kernel
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2810tl c2810tr (by decide +kernel) c2810tl_closed c2810tr_closed
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 24770388477
noncomputable def c2811tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032003c4c03d03ff4300c000c033f00ffc00f31
noncomputable def c2811tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00ffc33ff03ffcf03f03fcb300303f0c30ff
noncomputable def c2811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2811tl c2811tr
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2811t⟩
theorem c2811tl_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tl.values = true := by
  decide +kernel
theorem c2811tr_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tr.values = true := by
  decide +kernel
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2811tl c2811tr (by decide +kernel) c2811tl_closed c2811tr_closed
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 450396477
noncomputable def c2812tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c030033103cc433f0000c030f00f3c03ff0
noncomputable def c2812tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c30c30330cc03200cf403fd03ff73003
noncomputable def c2812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2812tl c2812tr
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2812t⟩
theorem c2812tl_closed : every (GhostNGram.checkLocal c2812M c2812S 2) c2812tl.values = true := by
  decide +kernel
theorem c2812tr_closed : every (GhostNGram.checkLocal c2812M c2812S 2) c2812tr.values = true := by
  decide +kernel
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 2) c2812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2812tl c2812tr (by decide +kernel) c2812tl_closed c2812tr_closed
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 520708477
noncomputable def c2813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80cdc33703200c40f100c0c3030330f1
noncomputable def c2813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33c38c03330c30e3cc800ec03b30e
noncomputable def c2813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2813tl c2813tr
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2813t⟩
theorem c2813tl_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tl.values = true := by
  decide +kernel
theorem c2813tr_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tr.values = true := by
  decide +kernel
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2813tl c2813tr (by decide +kernel) c2813tl_closed c2813tr_closed
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 520716477
noncomputable def c2814tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc70331cffc0300cc00c433f0ccfc030f0000c03030cc3c03ff0
noncomputable def c2814tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd03f3700cd00f3703cd003c700f103cc70f3133cc400cd
noncomputable def c2814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c2814tll c2814tlr
noncomputable def c2814trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03b30030303b0c0e33038cc320f0c80c3233f34c032c30c8c00e
noncomputable def c2814trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f033fc0f0f0333c0c3f03ccc0cf303c0c0cc3030cc0c0f03
noncomputable def c2814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c2814trl c2814trr
noncomputable def c2814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c2814tl c2814tr
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xccc00), c2814t⟩
theorem c2814tll_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tll.values = true := by
  decide +kernel
theorem c2814tlr_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tlr.values = true := by
  decide +kernel
theorem c2814tl_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c2814tll c2814tlr (by decide +kernel) c2814tll_closed c2814tlr_closed
theorem c2814trl_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814trl.values = true := by
  decide +kernel
theorem c2814trr_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814trr.values = true := by
  decide +kernel
theorem c2814tr_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c2814trl c2814trr (by decide +kernel) c2814trl_closed c2814trr_closed
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c2814tl c2814tr (by decide +kernel) c2814tl_closed c2814tr_closed
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 520772477
noncomputable def c2815tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c2815tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4fccf3303cccf33fcc
noncomputable def c2815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2815tll c2815tlr
noncomputable def c2815trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3f43fdcff403dcfc4ff1ffc40fd
noncomputable def c2815trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3cecf380cec0c800ec03b0ce
noncomputable def c2815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2815trl c2815trr
noncomputable def c2815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2815tl c2815tr
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2815t⟩
theorem c2815tll_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815tll.values = true := by
  decide +kernel
theorem c2815tlr_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815tlr.values = true := by
  decide +kernel
theorem c2815tl_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2815tll c2815tlr (by decide +kernel) c2815tll_closed c2815tlr_closed
theorem c2815trl_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815trl.values = true := by
  decide +kernel
theorem c2815trr_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815trr.values = true := by
  decide +kernel
theorem c2815tr_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2815trl c2815trr (by decide +kernel) c2815trl_closed c2815trr_closed
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2815tl c2815tr (by decide +kernel) c2815tl_closed c2815tr_closed
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 520780477
noncomputable def c2816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ccc00c0c303033ccc
noncomputable def c2816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c00ec03b0fd3fc7ff103f7032
noncomputable def c2816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2816tl c2816tr
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2816t⟩
theorem c2816tl_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tl.values = true := by
  decide +kernel
theorem c2816tr_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tr.values = true := by
  decide +kernel
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2816tl c2816tr (by decide +kernel) c2816tl_closed c2816tr_closed
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 520796477
noncomputable def c2817tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303030fcc
noncomputable def c2817tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0320ccb0fdcfc403d03f43fd
noncomputable def c2817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2817tll c2817tlr
noncomputable def c2817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0f3c33f0fcc3c30ccc30f0cc03c33b3cecc3800ec03830e3c380c3
noncomputable def c2817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2817tl c2817tr
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2817t⟩
theorem c2817tll_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tll.values = true := by
  decide +kernel
theorem c2817tlr_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tlr.values = true := by
  decide +kernel
theorem c2817tl_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2817tll c2817tlr (by decide +kernel) c2817tll_closed c2817tlr_closed
theorem c2817tr_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tr.values = true := by
  decide +kernel
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2817tl c2817tr (by decide +kernel) c2817tl_closed c2817tr_closed
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 533508477
noncomputable def c2818tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c800f100334c0320f0c0300c000c03030030c03c0c
noncomputable def c2818tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30f3c03ccc0c30c300c38c30e30cc8c00e3303b3003
noncomputable def c2818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2818tl c2818tr
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2818t⟩
theorem c2818tl_closed : every (GhostNGram.checkLocal c2818M c2818S 2) c2818tl.values = true := by
  decide +kernel
theorem c2818tr_closed : every (GhostNGram.checkLocal c2818M c2818S 2) c2818tr.values = true := by
  decide +kernel
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 2) c2818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2818tl c2818tr (by decide +kernel) c2818tl_closed c2818tr_closed
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 533516477
noncomputable def c2819tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c800cd300c80c320c0303c0c000c030300f0c000f1
noncomputable def c2819tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30c03030cc0f330330c3b3003300380c0e3303b3c03
noncomputable def c2819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c2819tl c2819tr
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2819t⟩
theorem c2819tl_closed : every (GhostNGram.checkLocal c2819M c2819S 2) c2819tl.values = true := by
  decide +kernel
theorem c2819tr_closed : every (GhostNGram.checkLocal c2819M c2819S 2) c2819tr.values = true := by
  decide +kernel
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 2) c2819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c2819tl c2819tr (by decide +kernel) c2819tl_closed c2819tr_closed
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 533572477
noncomputable def c2820t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300330338ccce300c800fd033f4c00e003c4300c0cf303330000c0303000fc00ff1
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c2820t⟩
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820t.values = true := by
  decide +kernel
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 533580477
noncomputable def c2821t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00c00fd300c8c00e0c33000f1000c030300c03003f1
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2821t⟩
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 2) c2821t.values = true := by
  decide +kernel
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 533596477
noncomputable def c2822tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3203cc800f1003f4c0320f0c0300c000c03030030c03c0c
noncomputable def c2822tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0f3f0300f0c33c333c3b300330038cc0e03c3b3c03
noncomputable def c2822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c2822tl c2822tr
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c2822t⟩
theorem c2822tl_closed : every (GhostNGram.checkLocal c2822M c2822S 2) c2822tl.values = true := by
  decide +kernel
theorem c2822tr_closed : every (GhostNGram.checkLocal c2822M c2822S 2) c2822tr.values = true := by
  decide +kernel
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 2) c2822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c2822tl c2822tr (by decide +kernel) c2822tl_closed c2822tr_closed
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 536772477
noncomputable def c2823tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c33333f03fc3ff033c3cf000c0c30f0c03f0
noncomputable def c2823tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33313cc4c31f0c4331ff300310f333cc3f33031
noncomputable def c2823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2823tll c2823tlr
noncomputable def c2823trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40fdc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c2823trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0ce0f3b3ce003b00e3ff7ffdc0c80ce
noncomputable def c2823tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2823trl c2823trr
noncomputable def c2823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2823tl c2823tr
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2823t⟩
theorem c2823tll_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tll.values = true := by
  decide +kernel
theorem c2823tlr_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tlr.values = true := by
  decide +kernel
theorem c2823tl_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2823tll c2823tlr (by decide +kernel) c2823tll_closed c2823tlr_closed
theorem c2823trl_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823trl.values = true := by
  decide +kernel
theorem c2823trr_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823trr.values = true := by
  decide +kernel
theorem c2823tr_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2823trl c2823trr (by decide +kernel) c2823trl_closed c2823trr_closed
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2823tl c2823tr (by decide +kernel) c2823tl_closed c2823tr_closed
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 536780477
noncomputable def c2824tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030cccf333cf000c0c30f0c3ff0
noncomputable def c2824tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7f3103c7c3100c703130c4f31
noncomputable def c2824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2824tll c2824tlr
noncomputable def c2824trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40fdcfc4ff1ffc70fd
noncomputable def c2824trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f0cecf3800e3ff7ffdc0cb00e
noncomputable def c2824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2824trl c2824trr
noncomputable def c2824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2824tl c2824tr
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2824t⟩
theorem c2824tll_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tll.values = true := by
  decide +kernel
theorem c2824tlr_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tlr.values = true := by
  decide +kernel
theorem c2824tl_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2824tll c2824tlr (by decide +kernel) c2824tll_closed c2824tlr_closed
theorem c2824trl_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824trl.values = true := by
  decide +kernel
theorem c2824trr_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824trr.values = true := by
  decide +kernel
theorem c2824tr_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2824trl c2824trr (by decide +kernel) c2824trl_closed c2824trr_closed
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2824tl c2824tr (by decide +kernel) c2824tl_closed c2824tr_closed
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 543044477
noncomputable def c2825t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00cc00e0000c3003000c8c032000c0300c003c4000e
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2825t⟩
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825t.values = true := by
  decide +kernel
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 549516477
noncomputable def c2826t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c3303030f80c32300fb30030333400f1303343330000c330300c030c032
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2826t⟩
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826t.values = true := by
  decide +kernel
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 549572477
noncomputable def c2827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4fcc0f333ccff30cccffc0c0ccfc003030c03f03fc3ccc
noncomputable def c2827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c3fecff80fe00fb03ec3fbffdcff4ffdc3f4ff1ffc40fd0ff7032
noncomputable def c2827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2827tl c2827tr
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2827t⟩
theorem c2827tl_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827tl.values = true := by
  decide +kernel
theorem c2827tr_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827tr.values = true := by
  decide +kernel
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2827tl c2827tr (by decide +kernel) c2827tl_closed c2827tr_closed
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 549580477
noncomputable def c2828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4ccc00c0c303033ccc
noncomputable def c2828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0fb0fd3fc7ff103f7032
noncomputable def c2828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2828tl c2828tr
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2828t⟩
theorem c2828tl_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tl.values = true := by
  decide +kernel
theorem c2828tr_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tr.values = true := by
  decide +kernel
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2828tl c2828tr (by decide +kernel) c2828tl_closed c2828tr_closed
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 549596477
noncomputable def c2829t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff0c33c303f0c0f3e03cc8c03ecc00c0ffd003c4c0fd0ffc00030cc0c033f00c030c032
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2829t⟩
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 2) c2829t.values = true := by
  decide +kernel
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 552708477
noncomputable def c2830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c0c00c3c303030c31
noncomputable def c2830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03ccf8f3efcfb03ef33703200f833e
noncomputable def c2830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2830tl c2830tr
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2830t⟩
theorem c2830tl_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tl.values = true := by
  decide +kernel
theorem c2830tr_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tr.values = true := by
  decide +kernel
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2830tl c2830tr (by decide +kernel) c2830tl_closed c2830tr_closed
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 552772477
noncomputable def c2831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c43cccf300cc00c3c3030330cc
noncomputable def c2831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f03e03fb032c3c4c3d33f403e
noncomputable def c2831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2831tl c2831tr
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2831t⟩
theorem c2831tl_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tl.values = true := by
  decide +kernel
theorem c2831tr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tr.values = true := by
  decide +kernel
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2831tl c2831tr (by decide +kernel) c2831tl_closed c2831tr_closed
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 552780477
noncomputable def c2832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1ff33ccc3f30c0c00c3c303330c31
noncomputable def c2832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c03c0fb03200fb0fe3ff43fdcff4cfd03f70fdf3f7ffd
noncomputable def c2832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2832tl c2832tr
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2832t⟩
theorem c2832tl_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tl.values = true := by
  decide +kernel
theorem c2832tr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tr.values = true := by
  decide +kernel
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2832tl c2832tr (by decide +kernel) c2832tl_closed c2832tr_closed
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 552788477
noncomputable def c2833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe300f03ec0c803e0ff80f1c3c4c0c00c3c3030c4cfd
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2833t⟩
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833t.values = true := by
  decide +kernel
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 565452477
noncomputable def c2834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c330cccf333cf030330f000c00f033c00cc
noncomputable def c2834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300ffcdc0c803e0f373cdcfc4ff1ffc4fcd
noncomputable def c2834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2834tl c2834tr
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2834t⟩
theorem c2834tl_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tl.values = true := by
  decide +kernel
theorem c2834tr_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tr.values = true := by
  decide +kernel
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2834tl c2834tr (by decide +kernel) c2834tl_closed c2834tr_closed
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 565460477
noncomputable def c2835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f10fc40313333ccc03c4cf0f3c00f000c0c30c3c0c0c
noncomputable def c2835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e300f0323f37fcd00fb0cd0f3400d3fc7ff103373cd
noncomputable def c2835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2835tl c2835tr
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2835t⟩
theorem c2835tl_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tl.values = true := by
  decide +kernel
theorem c2835tr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tr.values = true := by
  decide +kernel
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2835tl c2835tr (by decide +kernel) c2835tl_closed c2835tr_closed
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 565468477
noncomputable def c2836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c7fcc03c7ccc3030ccc3f30ff00fc33f033c003003c30f0f3c3ff0
noncomputable def c2836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03f803ec0fb0feff373cd3f37ff1cfc4ff10f37032
noncomputable def c2836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2836tl c2836tr
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2836t⟩
theorem c2836tl_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tl.values = true := by
  decide +kernel
theorem c2836tr_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tr.values = true := by
  decide +kernel
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2836tl c2836tr (by decide +kernel) c2836tl_closed c2836tr_closed
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 565500477
noncomputable def c2837t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fb300300f340fcd300c8300c03cc433f0000c030f00ffc000f1
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2837t⟩
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 2) c2837t.values = true := by
  decide +kernel
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 565508477
noncomputable def c2838tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c430cc0f3303cf0000c030f0033c0300c
noncomputable def c2838tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0ccf3ecc00cc03e00f34c03203cc80f3e
noncomputable def c2838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2838tl c2838tr
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c2838t⟩
theorem c2838tl_closed : every (GhostNGram.checkLocal c2838M c2838S 2) c2838tl.values = true := by
  decide +kernel
theorem c2838tr_closed : every (GhostNGram.checkLocal c2838M c2838S 2) c2838tr.values = true := by
  decide +kernel
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 2) c2838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2838tl c2838tr (by decide +kernel) c2838tl_closed c2838tr_closed
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 565516477
noncomputable def c2839tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf34c0320f33000f100fc4300c0f03030f0000c000f00f3c030cc
noncomputable def c2839tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f33c3cf00c0f030fc0ccc3e33cf8c03e330c8cf32030fb3003
noncomputable def c2839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c2839tl c2839tr
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2839t⟩
theorem c2839tl_closed : every (GhostNGram.checkLocal c2839M c2839S 2) c2839tl.values = true := by
  decide +kernel
theorem c2839tr_closed : every (GhostNGram.checkLocal c2839M c2839S 2) c2839tr.values = true := by
  decide +kernel
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 2) c2839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c2839tl c2839tr (by decide +kernel) c2839tl_closed c2839tr_closed
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 565532477
noncomputable def c2840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc4cccf3300f133c3cf000c00f0c3c0c0c
noncomputable def c2840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f03200fb03ecff4ffd3fc7ff10ff7ffd
noncomputable def c2840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2840tl c2840tr
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2840t⟩
theorem c2840tl_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840tl.values = true := by
  decide +kernel
theorem c2840tr_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840tr.values = true := by
  decide +kernel
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2840tl c2840tr (by decide +kernel) c2840tl_closed c2840tr_closed
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 565540477
noncomputable def c2841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f10fc7c313333ccc03c4cf0f3c00f000c3c30c3c0c0c
noncomputable def c2841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e300f0323ff7ffd00fbcfd0ff7c3d3fc7ff133f73fd
noncomputable def c2841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2841tl c2841tr
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2841t⟩
theorem c2841tl_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tl.values = true := by
  decide +kernel
theorem c2841tr_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tr.values = true := by
  decide +kernel
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2841tl c2841tr (by decide +kernel) c2841tl_closed c2841tr_closed
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 565548477
noncomputable def c2842tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c2842tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1ff300f1c3c73cc3333ccc0f30fcc
noncomputable def c2842tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2842tll c2842tlr
noncomputable def c2842trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303efff703200fb3fd3fc7ff10ff4ffd
noncomputable def c2842trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cffefff83fec3f8cfef3fb3fe
noncomputable def c2842tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2842trl c2842trr
noncomputable def c2842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2842tl c2842tr
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2842t⟩
theorem c2842tll_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tll.values = true := by
  decide +kernel
theorem c2842tlr_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tlr.values = true := by
  decide +kernel
theorem c2842tl_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2842tll c2842tlr (by decide +kernel) c2842tll_closed c2842tlr_closed
theorem c2842trl_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842trl.values = true := by
  decide +kernel
theorem c2842trr_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842trr.values = true := by
  decide +kernel
theorem c2842tr_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2842trl c2842trr (by decide +kernel) c2842trl_closed c2842trr_closed
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2842tl c2842tr (by decide +kernel) c2842tl_closed c2842tr_closed
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 565572477
noncomputable def c2843tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0cf000c00f0c3c3cf0
noncomputable def c2843tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff303cc3030cccf3333cc
noncomputable def c2843tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c2843tll c2843tlr
noncomputable def c2843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c3fecff80fe00fb03ec3fbffdcff4ffdffc43f1cfc4ff10ff7032
noncomputable def c2843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2843tl c2843tr
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2843t⟩
theorem c2843tll_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tll.values = true := by
  decide +kernel
theorem c2843tlr_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tlr.values = true := by
  decide +kernel
theorem c2843tl_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c2843tll c2843tlr (by decide +kernel) c2843tll_closed c2843tlr_closed
theorem c2843tr_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tr.values = true := by
  decide +kernel
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2843tl c2843tr (by decide +kernel) c2843tl_closed c2843tr_closed
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 565580477
noncomputable def c2844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13f30cccf333fccffc3cf03fc30f000c00f033c0c0c
noncomputable def c2844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe300f03ec0c803ec3fb3fd3ff7ff1cfc4ff10ff7ffd
noncomputable def c2844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2844tl c2844tr
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2844t⟩
theorem c2844tl_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tl.values = true := by
  decide +kernel
theorem c2844tr_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tr.values = true := by
  decide +kernel
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2844tl c2844tr (by decide +kernel) c2844tl_closed c2844tr_closed
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 565596477
noncomputable def c2845tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10c3303ccc003c43cf0000c030f0033c0300c
noncomputable def c2845tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc3cc00c33c303f0c0f3e300c80f32300f8cf3e
noncomputable def c2845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2845tl c2845tr
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2845t⟩
theorem c2845tl_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845tl.values = true := by
  decide +kernel
theorem c2845tr_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845tr.values = true := by
  decide +kernel
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2845tl c2845tr (by decide +kernel) c2845tl_closed c2845tr_closed
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 568644477
noncomputable def c2846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300fcf1c0c803e03c70f100c0c0cf030cf1
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2846t⟩
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  decide +kernel
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 575044477
noncomputable def c2847t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc30f30c033ecc00c30c3300c80332000c0300c003c4c03e
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2847t⟩
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 2) c2847t.values = true := by
  decide +kernel
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 3138292477
noncomputable def c2848tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030ccc030030cfccc333303ccc0300cf0cc3033030cc33030000c0303000cc03330
noncomputable def c2848tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf1333c7ccf1033c700f1303c70cf1300c7f30cc00c7330cf0c30330c3cc3000f1
noncomputable def c2848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c2848tll c2848tlr
noncomputable def c2848trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0323f337fccd0f334cccdf33373ccd03334c0cdf033400cd3f3c7fcf1c03370ccd
noncomputable def c2848trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03cc00ff003f300ff33cb0cf2333cbc0f2c03c8c0f2033cb3003
noncomputable def c2848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2848trl c2848trr
noncomputable def c2848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c2848tl c2848tr
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2848t⟩
theorem c2848tll_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tll.values = true := by
  decide +kernel
theorem c2848tlr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tlr.values = true := by
  decide +kernel
theorem c2848tl_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c2848tll c2848tlr (by decide +kernel) c2848tll_closed c2848tlr_closed
theorem c2848trl_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848trl.values = true := by
  decide +kernel
theorem c2848trr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848trr.values = true := by
  decide +kernel
theorem c2848tr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2848trl c2848trr (by decide +kernel) c2848trl_closed c2848trr_closed
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c2848tl c2848tr (by decide +kernel) c2848tl_closed c2848tr_closed
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 3138308477
noncomputable def c2849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80cdc33703200c40f100c0c3030330f1
noncomputable def c2849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc03c30fcc3fcc33cc8c03330c00f
noncomputable def c2849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2849tl c2849tr
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2849t⟩
theorem c2849tl_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849tl.values = true := by
  decide +kernel
theorem c2849tr_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849tr.values = true := by
  decide +kernel
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2849tl c2849tr (by decide +kernel) c2849tl_closed c2849tr_closed
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 3138316477
noncomputable def c2850tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa9000375d00203755d74aa90000ba100203762ec400855d8bb1042e01bab8010bbaaeae00000000060152b8000180000a00014300000003281
noncomputable def c2850tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3aaec43015401bb12c0003b0c8170154002247c0028dd862b0001842100c0003b0840301540000e08aa380004030000842100c00055d8403
noncomputable def c2850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2237486941) c2850tl c2850tr
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x157606ec55d51baaeab80373b08c21084200018000), (unpackWindows 5 3 5 0x1552002002a80028000), c2850t⟩
theorem c2850tl_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850tl.values = true := by
  decide +kernel
theorem c2850tr_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850tr.values = true := by
  decide +kernel
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2237486941) c2850tl c2850tr (by decide +kernel) c2850tl_closed c2850tr_closed
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 3138388477
noncomputable def c2851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdc0cb0f1c0f40fd00c703100c0c3030300f1
noncomputable def c2851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c00fc03fc0f3fcbff2f3c83f2cfc8c03
noncomputable def c2851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2851tl c2851tr
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2851t⟩
theorem c2851tl_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tl.values = true := by
  decide +kernel
theorem c2851tr_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tr.values = true := by
  decide +kernel
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2851tl c2851tr (by decide +kernel) c2851tl_closed c2851tr_closed
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 3138396477
noncomputable def c2852tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa900037dd002037d5f74aa90000ba1002037e2ec400855f8bb1042e01beb8010bbeafae00000000060152b8000180000a00014300000003281
noncomputable def c2852tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3eafc43015401bf12c0003f0c8170154002247c0028df862b0001842100c0003f0840301540000e08aa380004030000842100c00055f8403
noncomputable def c2852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2237618141) c2852tl c2852tr
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x157e06fc55f51beafabc037bf08c21084200018000), (unpackWindows 5 3 5 0x1552002002a80028000), c2852t⟩
theorem c2852tl_closed : every (GhostNGram.checkLocal c2852M c2852S 2) c2852tl.values = true := by
  decide +kernel
theorem c2852tr_closed : every (GhostNGram.checkLocal c2852M c2852S 2) c2852tr.values = true := by
  decide +kernel
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 2) c2852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2237618141) c2852tl c2852tr (by decide +kernel) c2852tl_closed c2852tr_closed
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 8258292477
noncomputable def c2853tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccc0f30fcc3c3000c303030c0330
noncomputable def c2853tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1fc300f1c3c730c3033c0c0c30f0c
noncomputable def c2853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c2853tll c2853tlr
noncomputable def c2853trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0c8332cccbccd03370cd3334032
noncomputable def c2853trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f303c30fcc3c00f300cf03330f00f
noncomputable def c2853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2853trl c2853trr
noncomputable def c2853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2853tl c2853tr
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2853t⟩
theorem c2853tll_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853tll.values = true := by
  decide +kernel
theorem c2853tlr_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853tlr.values = true := by
  decide +kernel
theorem c2853tl_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c2853tll c2853tlr (by decide +kernel) c2853tll_closed c2853tlr_closed
theorem c2853trl_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853trl.values = true := by
  decide +kernel
theorem c2853trr_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853trr.values = true := by
  decide +kernel
theorem c2853tr_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2853trl c2853trr (by decide +kernel) c2853trl_closed c2853trr_closed
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2853tl c2853tr (by decide +kernel) c2853tl_closed c2853tr_closed
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 8258308477
noncomputable def c2854tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c800f100334c0320f0c0300c000c03030030c03c0c
noncomputable def c2854tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3cc00f3303c030fccc0c30c330ccb3003cf00f30c3
noncomputable def c2854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2854tl c2854tr
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2854t⟩
theorem c2854tl_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tl.values = true := by
  decide +kernel
theorem c2854tr_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tr.values = true := by
  decide +kernel
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2854tl c2854tr (by decide +kernel) c2854tl_closed c2854tr_closed
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 8258316477
noncomputable def c2855tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0cf0c000c00c303030c300c
noncomputable def c2855tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323337ccd00c80cdc3c4cf1f3c70cd
noncomputable def c2855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2855tll c2855tlr
noncomputable def c2855trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03f00c303cc0f003cccb0f2000cc03
noncomputable def c2855trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cc0f330c00fc03fc0f
noncomputable def c2855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c2855trl c2855trr
noncomputable def c2855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2855tl c2855tr
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2855t⟩
theorem c2855tll_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tll.values = true := by
  decide +kernel
theorem c2855tlr_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tlr.values = true := by
  decide +kernel
theorem c2855tl_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2855tll c2855tlr (by decide +kernel) c2855tll_closed c2855tlr_closed
theorem c2855trl_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855trl.values = true := by
  decide +kernel
theorem c2855trr_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855trr.values = true := by
  decide +kernel
theorem c2855tr_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c2855trl c2855trr (by decide +kernel) c2855trl_closed c2855trr_closed
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2855tl c2855tr (by decide +kernel) c2855tl_closed c2855tr_closed
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 8258388477
noncomputable def c2856tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc800f1003f4300c000c0303000030030c
noncomputable def c2856tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cc00f0c03f3003003c803f20c00c000f
noncomputable def c2856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2856tl c2856tr
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2856t⟩
theorem c2856tl_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856tl.values = true := by
  decide +kernel
theorem c2856tr_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856tr.values = true := by
  decide +kernel
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2856tl c2856tr (by decide +kernel) c2856tl_closed c2856tr_closed
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
