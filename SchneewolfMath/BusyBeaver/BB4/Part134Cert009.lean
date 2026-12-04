import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def c778M : Machine 4 := unpackMachine4 14977451257
noncomputable def c778tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3030ccc3300cffc000cf033cf0fcc00f00cc003030c3c303cc03f0
noncomputable def c778tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dcf0400dc30730103043c1c007fcc00043ccc333ccccf30301
noncomputable def c778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c778tll c778tlr
noncomputable def c778trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c08302cc08c02000b002f008fcd0f373cd333730d03370cdf337fcd
noncomputable def c778trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff30fc03fc0ffc3ff3ccf33fcccc3300cf033f0cfff3
noncomputable def c778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c778trl c778trr
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c778t⟩
theorem c778tll_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tll.values = true := by
  decide +kernel
theorem c778tlr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tlr.values = true := by
  decide +kernel
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c778tll c778tlr (by decide +kernel) c778tll_closed c778tlr_closed
theorem c778trl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778trl.values = true := by
  decide +kernel
theorem c778trr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778trr.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c778trl c778trr (by decide +kernel) c778trl_closed c778trr_closed
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 14977451277
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0fc33333c3cff033cc0ccf033030cc0302fc3370002003040030fc0c3c00c3c337c033
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 2) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 14977451337
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1033730cc03030cc333f30f3c3c3000c0c303cc000c
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f3ccff33f3cc03330cffcdf334fcd0c0bc33
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 14977451377
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf3340c1cc330cc033700cf3c000c3cc003030c3c30fcc030c
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcc3ff0ffcf33ccff3300fcc33fc080330c08002300bc023c0bc33
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 14977451477
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc00bf0cd0c00bc0cd0033700cd3c33400c1c00f3c03cfc0c000300c0c33030000f300c1
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0ff003ff00fff0f3fccccf0f3000fc33333f0cffc33c30cf0302f0c080c33f30cf3333
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 2) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 14977451537
noncomputable def c783tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303c0fc0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c783tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcf3f03fccff30fcccf3f3c03f0cfc
noncomputable def c783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c783tll c783tlr
noncomputable def c783trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f37fcd0c0bccd03043c133343cd
noncomputable def c783trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf3f0ccf33fccfff3
noncomputable def c783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c783trl c783trr
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c783t⟩
theorem c783tll_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tll.values = true := by
  decide +kernel
theorem c783tlr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tlr.values = true := by
  decide +kernel
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c783tll c783tlr (by decide +kernel) c783tll_closed c783tlr_closed
theorem c783trl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783trl.values = true := by
  decide +kernel
theorem c783trr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783trr.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c783trl c783trr (by decide +kernel) c783trl_closed c783trr_closed
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 14977459217
noncomputable def c784tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3c00010c04f3000c0c30f0c3f30
noncomputable def c784tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdc334ccdf33730d003700d0c340cd
noncomputable def c784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c784tll c784tlr
noncomputable def c784trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33fc08033c0cf302000b0020c08f02
noncomputable def c784trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcc3ff0fc03f3ccff33f3cf03f
noncomputable def c784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c784trl c784trr
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c784t⟩
theorem c784tll_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tll.values = true := by
  decide +kernel
theorem c784tlr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tlr.values = true := by
  decide +kernel
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c784tll c784tlr (by decide +kernel) c784tll_closed c784tlr_closed
theorem c784trl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784trl.values = true := by
  decide +kernel
theorem c784trr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784trr.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c784trl c784trr (by decide +kernel) c784trl_closed c784trr_closed
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 14983867217
noncomputable def c785tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100340010c040c13cc3f3000c0c30f0c3cf0
noncomputable def c785tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08002c008302f334fcd03370cd3337fcd
noncomputable def c785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c785tll c785tlr
noncomputable def c785trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cf0ce00cf033c03830efc080c2003b30e
noncomputable def c785trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcff03f30ffc3f33cfcf3ccccf33fccc03f
noncomputable def c785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c785trl c785trr
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c785t⟩
theorem c785tll_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tll.values = true := by
  decide +kernel
theorem c785tlr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tlr.values = true := by
  decide +kernel
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c785tll c785tlr (by decide +kernel) c785tll_closed c785tlr_closed
theorem c785trl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785trl.values = true := by
  decide +kernel
theorem c785trr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785trr.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c785trl c785trr (by decide +kernel) c785trl_closed c785trr_closed
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 14987067217
noncomputable def c786tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340c1c3040cd3cc3f3000c0c30f0c3cf0
noncomputable def c786tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2cc08f02fc08002f334fcdff34302
noncomputable def c786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c786tll c786tlr
noncomputable def c786trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c0ccc33f0cf0cec03830ecc38033
noncomputable def c786trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fc0fcc3ff0ffcf33ccff3333cc03f
noncomputable def c786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c786trl c786trr
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c786t⟩
theorem c786tll_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tll.values = true := by
  decide +kernel
theorem c786tlr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tlr.values = true := by
  decide +kernel
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c786tll c786tlr (by decide +kernel) c786tll_closed c786tlr_closed
theorem c786trl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786trl.values = true := by
  decide +kernel
theorem c786trr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786trr.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c786trl c786trr (by decide +kernel) c786trl_closed c786trr_closed
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 14990267217
noncomputable def c787tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc337cf003070c13cc3f3000c0c30f0c0cf0
noncomputable def c787tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3b3023c0bf023f37fcdf3343cdcf34302
noncomputable def c787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c787tll c787tlr
noncomputable def c787trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc33f0cc333c3380330c3b30e033b033
noncomputable def c787trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f00ff03f03cccf3f3ccc3f
noncomputable def c787tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c787trl c787trr
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c787t⟩
theorem c787tll_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tll.values = true := by
  decide +kernel
theorem c787tlr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tlr.values = true := by
  decide +kernel
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c787tll c787tlr (by decide +kernel) c787tll_closed c787tlr_closed
theorem c787trl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787trl.values = true := by
  decide +kernel
theorem c787trr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787trr.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c787trl c787trr (by decide +kernel) c787trl_closed c787trr_closed
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 14996667217
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcd0c0bccd0334ccd3f37f30f3c3c3000c0c303cc00c1
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f3ccff33f3cc03330cf30ec03830ec33bc33
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 14999867217
noncomputable def c789tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04c01f007cf000c3c30fcc0001
noncomputable def c789tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f37c0d030400d3034ccd
noncomputable def c789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c789tll c789tlr
noncomputable def c789trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc38c0ef03800ec008302cc0b00e
noncomputable def c789trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c789trl c789trr
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c789t⟩
theorem c789tll_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tll.values = true := by
  decide +kernel
theorem c789tlr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tlr.values = true := by
  decide +kernel
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c789tll c789tlr (by decide +kernel) c789tll_closed c789tlr_closed
theorem c789trl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trl.values = true := by
  decide +kernel
theorem c789trr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trr.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c789trl c789trr (by decide +kernel) c789trl_closed c789trr_closed
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 15003067217
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc08c02f00bfcdf334fcd00080cdf3c00c13cc003030c3c30fcc0ccd
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcc3ff0ffcf33ccff3300fcc33c3380330c3bf02003b00ecc3bc33
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 15006267217
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0bccd3f37fcdf3c00c100c3c30fcc0ccd
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f30cfc33cc3b0ce00ccf33
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 15012667217
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c0bc302fc337c0cd3c33403020033400c1c03073030000c03030fc0c300cd
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f3fc0fff3330cccf33333c3cfcc333f0cc0c33c00fbc03ec30cffc33
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 2) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 15015867217
noncomputable def c793tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304c013c040c13cc3f3000c0c30f0c3cf0
noncomputable def c793tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc08fcdff37002c334ccd3034f0d0337ccd
noncomputable def c793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c793tll c793tlr
noncomputable def c793trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf33ec3f803300fb03e3c0bf02c30833e
noncomputable def c793trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fc0fcc3ff0ffcf3f0ccf33fccc03f
noncomputable def c793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c793trl c793trr
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c793t⟩
theorem c793tll_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tll.values = true := by
  decide +kernel
theorem c793tlr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tlr.values = true := by
  decide +kernel
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c793tll c793tlr (by decide +kernel) c793tll_closed c793tlr_closed
theorem c793trl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793trl.values = true := by
  decide +kernel
theorem c793trr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793trr.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c793trl c793trr (by decide +kernel) c793trl_closed c793trr_closed
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 15019067217
noncomputable def c794tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd03070c10337f3033c3c3000c0c303cc3cf0
noncomputable def c794tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f023308302cc08f02ff34c020f373cd3f37c02
noncomputable def c794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c794tll c794tlr
noncomputable def c794trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303330cc0fec3f80330cfb33e00fb03e30f8f3e
noncomputable def c794trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffc3f0cff33f00ff03f3ccff33f3ccc3f
noncomputable def c794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c794trl c794trr
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c794t⟩
theorem c794tll_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tll.values = true := by
  decide +kernel
theorem c794tlr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tlr.values = true := by
  decide +kernel
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c794tll c794tlr (by decide +kernel) c794tll_closed c794tlr_closed
theorem c794trl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794trl.values = true := by
  decide +kernel
theorem c794trr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794trr.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c794trl c794trr (by decide +kernel) c794trl_closed c794trr_closed
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 15022267217
noncomputable def c795tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf3c00c1c304f3000c0c30f0c3f30
noncomputable def c795tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0b3023c0bfcd3337ccd3f34302
noncomputable def c795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c795tll c795tlr
noncomputable def c795trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33c0ccc33f0cf0fec0f833eccf8033
noncomputable def c795trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cff03f33cfcf300fcc3f
noncomputable def c795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c795trl c795trr
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c795t⟩
theorem c795tll_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tll.values = true := by
  decide +kernel
theorem c795tlr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tlr.values = true := by
  decide +kernel
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c795tll c795tlr (by decide +kernel) c795tll_closed c795tlr_closed
theorem c795trl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795trl.values = true := by
  decide +kernel
theorem c795trr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795trr.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c795trl c795trr (by decide +kernel) c795trl_closed c795trr_closed
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 15031867217
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12e90c0ab1f000058e4d632bae5e4004ae579694d62002e5e400000643020012b9775540005e5d2014d62000fcd6b1cae577c800000000602b1680001800000000c805358caeff65
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4cba4a9b4d632bcb3dc09ade5d8934d620001a3c09a800389300120192a6c09d5d72bf60000321920c09add72ec6ac7cb95d6f809a8172ec6027405cafd80007486483
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78589606) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1797572bcaf2bae405ca575800b974801900018000), (unpackWindows 4 3 5 0x26a9ac40048000), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 2) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78589606) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 15038267217
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3cff03f030cc33333c3cff0cd00c0800c1000c3f0303c337c03e
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 2) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 14977475217
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c0bc302fc337c0cd3c33403020033400c1c03073030000c03030fc0c300cd
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03ffc0fc003f3c3cff0f3c00fc3333cccccfc33c30cfcc33ff0cff333
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 2) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 14977491257
noncomputable def c799tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3c33cf0ffc3c0c0cc0f3000c0c30f0c3f30
noncomputable def c799tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330d03343c1cf0700dcc040c1f333fccc0070c1
noncomputable def c799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c799tll c799tlr
noncomputable def c799trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0200cfc020c08f023f37fcd3337ccdcf34c02
noncomputable def c799trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcc3ff0fff3ff3cfff3f0ccf33fccc03f
noncomputable def c799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c799trl c799trr
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c799t⟩
theorem c799tll_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tll.values = true := by
  decide +kernel
theorem c799tlr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tlr.values = true := by
  decide +kernel
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c799tll c799tlr (by decide +kernel) c799tll_closed c799tlr_closed
theorem c799trl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799trl.values = true := by
  decide +kernel
theorem c799trr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799trr.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c799trl c799trr (by decide +kernel) c799trl_closed c799trr_closed
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 14977491277
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30200304f0cdfc334f30c000c3f0300cc33f30c
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fcf0f3fc3ccf333f03080c330cccff333
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 2) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 14977491297
noncomputable def c801tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc33c30c0cc33330c00c33030c000c0f030fc0c0c30c
noncomputable def c801tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c080302c0c08c302cc334f0cd0030700c10c337f0cd
noncomputable def c801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c801tll c801tlr
noncomputable def c801trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccffc330cccf33330f0cf3c33c30cccc33f30ccfc33
noncomputable def c801trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03ffc3cc303fcc0ffc0f3003cf00f3303ccf0f3
noncomputable def c801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258867) c801trl c801trr
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c801t⟩
theorem c801tll_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tll.values = true := by
  decide +kernel
theorem c801tlr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tlr.values = true := by
  decide +kernel
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c801tll c801tlr (by decide +kernel) c801tll_closed c801tlr_closed
theorem c801trl_closed : every (GhostNGram.checkLocal c801M c801S 2) c801trl.values = true := by
  decide +kernel
theorem c801trr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801trr.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258867) c801trl c801trr (by decide +kernel) c801trl_closed c801trr_closed
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 2) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 14977491337
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdff300c1fc3030c3c33ccc3033ff00033f3000c3c30f3c3c0c
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cc3023f37fcd00cff33
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 14977491357
noncomputable def c803tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c0030c0cf033cf000c3c30fcc3ff0
noncomputable def c803tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3034001fc33cccff300c1
noncomputable def c803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c803tll c803tlr
noncomputable def c803trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33000830200ccfcdfc34ccdf337fcd
noncomputable def c803trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff33ccff33f3cfc3f
noncomputable def c803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c803trl c803trr
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c803t⟩
theorem c803tll_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tll.values = true := by
  decide +kernel
theorem c803tlr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tlr.values = true := by
  decide +kernel
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c803tll c803tlr (by decide +kernel) c803tll_closed c803tlr_closed
theorem c803trl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803trl.values = true := by
  decide +kernel
theorem c803trr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803trr.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c803trl c803trr (by decide +kernel) c803trl_closed c803trr_closed
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 14977491397
noncomputable def c804tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f30f3c033000c0c30f0c0f30
noncomputable def c804tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340c10337ccc0c30f0cfc33fcc
noncomputable def c804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c804tll c804tlr
noncomputable def c804trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfc333ccc0333f37fcd0c08c33
noncomputable def c804trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3fffcc03f30fcf3f
noncomputable def c804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c804trl c804trr
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c804t⟩
theorem c804tll_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tll.values = true := by
  decide +kernel
theorem c804tlr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tlr.values = true := by
  decide +kernel
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c804tll c804tlr (by decide +kernel) c804tll_closed c804tlr_closed
theorem c804trl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804trl.values = true := by
  decide +kernel
theorem c804trr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804trr.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c804trl c804trr (by decide +kernel) c804trl_closed c804trr_closed
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 14977491437
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3337ffc0307f3c0cf0f3cf3f3ff0f3c0ff0fcc0030f0c033033c3c3c
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcff33f3cfc3ff0cc03330cffcd0f34fcd0c08f33
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 14977491477
noncomputable def c806tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1a3ad6b20006c6b5ac84ddb5ac6b200968075ac8025b58d6b2009b807acbc026f58eb2f000056ba18000000000602ef5800018000015aeb2913768003ac8
noncomputable def c806tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9b8075d35026f58d74d400057432014dde000f4b5377d6b1d2dbbd71ad63a2ef5d6b58e800123aeb370004c6bacdcbbd63ad63a00000003201
noncomputable def c806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1835752136) c806tll c806tlr
noncomputable def c806trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcc6b596a00335ad65a809c807596a027358d65a800c8eb596a0001a190c0937c800396a00131ad74d400056b5d3500000190c0937cd6b196a
noncomputable def c806trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4c6b26e700015ac9b9c09b80726e7026f58c9b9c0048eb26e7026f5d0de4c0048064b9b4dde000163d377d6ba58f026e000de4c004e864b9b
noncomputable def c806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13132931) c806trl c806trr
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1223384373) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xad755ad635a8eb5ac6a01d6b58e86400c95d0c0018000), (unpackWindows 4 3 5 0x26e9bbc0048000), c806t⟩
theorem c806tll_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tll.values = true := by
  decide +kernel
theorem c806tlr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tlr.values = true := by
  decide +kernel
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1835752136) c806tll c806tlr (by decide +kernel) c806tll_closed c806tlr_closed
theorem c806trl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806trl.values = true := by
  decide +kernel
theorem c806trr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806trr.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13132931) c806trl c806trr (by decide +kernel) c806trl_closed c806trr_closed
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 2) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1223384373) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 14977491497
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccdfff3f3cf3f00c10cf3ff0f0f3f3000c3c30f3c0f3c
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fcff3ffcff3f33ccf33fcccc330c08033f0cfcf3
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 14977491537
noncomputable def c808tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f03f0ffc00f000c3c30fcc3cf0
noncomputable def c808tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc3cf3f3c03f3cfc
noncomputable def c808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c808tll c808tlr
noncomputable def c808trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc30200ccfcd0f04ccdf337fcd
noncomputable def c808trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff33ccff33f3cfc3f
noncomputable def c808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c808trl c808trr
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c808t⟩
theorem c808tll_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tll.values = true := by
  decide +kernel
theorem c808tlr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tlr.values = true := by
  decide +kernel
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c808tll c808tlr (by decide +kernel) c808tll_closed c808tlr_closed
theorem c808trl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808trl.values = true := by
  decide +kernel
theorem c808trr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808trr.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c808trl c808trr (by decide +kernel) c808trl_closed c808trr_closed
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 14977491557
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03040cdf3f0f3cfcf3ffcf0f3cf0ffc033000c3c30fcc033c
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cc3023f37fcd00cff33
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 14977491597
noncomputable def c810tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c810tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f340c1fcf3cfcfff0ccd
noncomputable def c810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c810tll c810tlr
noncomputable def c810trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc0f3f3ccf3300ccc33f0cff33
noncomputable def c810trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0fff0fcf3ffcfccff
noncomputable def c810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c810trl c810trr
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c810t⟩
theorem c810tll_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tll.values = true := by
  decide +kernel
theorem c810tlr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tlr.values = true := by
  decide +kernel
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c810tll c810tlr (by decide +kernel) c810tll_closed c810tlr_closed
theorem c810trl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810trl.values = true := by
  decide +kernel
theorem c810trr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810trr.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c810trl c810trr (by decide +kernel) c810trl_closed c810trr_closed
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 14977499217
noncomputable def c811tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x26201d24d5316ca5293d0263294a4d5af78003a2d7bde000e8b4098d2529350001494a4940004a522010001294a495ef58000180000000006022d580001800000000c8053168003a2d
noncomputable def c811tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7bde01d24f4004ca529458b5e01d24f5af78e9293d7bde3a4a4f5af7807493d4c5a3a4a4f5af7d25293d7bdf494a4f5316d25293d6bdf294a4f5ef7ca5293d8b5f494a4f62d78e9293d
noncomputable def c811tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394387982653) c811tll c811tlr
noncomputable def c811trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8b5f2949f2daf7ca527cb0013291226c098d2526930012019226d316ca527cb0262000da4d316800058f7bde000163c0000c8648300000190c080004a443020001221920c098ca52693
noncomputable def c811trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1af780037d37bde000df4daf780747cb7bde3a49f2e2d780747cb7bde01d1f2d3168e927cb8b5e3a49f2daf7d2527cb4c5b4949f2e2d7d2527cb7bdf4949f2daf78e927cb
noncomputable def c811tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128100009931) c811trl c811trr
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1223240005) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe83a4a9294a52948801900018000), (unpackWindows 7 3 5 0x4c5ef7b5ef8b5e98b40048000), c811t⟩
theorem c811tll_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tll.values = true := by
  decide +kernel
theorem c811tlr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tlr.values = true := by
  decide +kernel
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394387982653) c811tll c811tlr (by decide +kernel) c811tll_closed c811tlr_closed
theorem c811trl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811trl.values = true := by
  decide +kernel
theorem c811trr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811trr.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128100009931) c811trl c811trr (by decide +kernel) c811trl_closed c811trr_closed
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1223240005) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 14983907217
noncomputable def c812tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32014d5e000f8b409d80709d8027636c276009db5b09d8abd601b5b02af58dad6c000000000602af58000180abd6000db02af5b5ad6c0
noncomputable def c812tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x30d84e1c535c0dad8714d70d6b61c400c0e138710012d84f9b535c00038714d5e36b78b5357b5ade2d0012384f9b535c006d871
noncomputable def c812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329158610477) c812tll c812tlr
noncomputable def c812trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1385920c09ab5b0b62000109c2d880000c86483026ad6f30f809a8070b62000109f309809a807cc3e026a36f30f809a8db0b62
noncomputable def c812trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1309c2b6d357b5b05cf0012385b75c004b616dd7026ad84df0d35780705cf026a000de4c0048064a9b026a384df0d3578db05cf
noncomputable def c812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329158161807) c812trl c812trr
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6c26384e13835b01b6001c1ad68dad00da01900018000), (unpackWindows 4 3 5 0x26a9abc0048000), c812t⟩
theorem c812tll_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tll.values = true := by
  decide +kernel
theorem c812tlr_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tlr.values = true := by
  decide +kernel
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329158610477) c812tll c812tlr (by decide +kernel) c812tll_closed c812tlr_closed
theorem c812trl_closed : every (GhostNGram.checkLocal c812M c812S 2) c812trl.values = true := by
  decide +kernel
theorem c812trr_closed : every (GhostNGram.checkLocal c812M c812S 2) c812trr.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329158161807) c812trl c812trr (by decide +kernel) c812trl_closed c812trr_closed
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 2) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 14987107217
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330e00c08c0c2f0308f0cd000c3f03000307f0cd
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fcf0f3fc3ccf333fcc380c330cccff333
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 14990307217
noncomputable def c814tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0b30cd3c337f0cd0030700c1000c0f030fc0c030cd
noncomputable def c814tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc38330eccc38f30ec0c38c30e30c0bc30200c3bc30e
noncomputable def c814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c814tll c814tlr
noncomputable def c814trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccffc330cccf33330f0cf3c33c30cccc33f30ccfc33
noncomputable def c814trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03ffc3cc303fcc0ffc0f3003cf00f3303ccf0f3
noncomputable def c814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258867) c814trl c814trr
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c814t⟩
theorem c814tll_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tll.values = true := by
  decide +kernel
theorem c814tlr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tlr.values = true := by
  decide +kernel
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c814tll c814tlr (by decide +kernel) c814tll_closed c814tlr_closed
theorem c814trl_closed : every (GhostNGram.checkLocal c814M c814S 2) c814trl.values = true := by
  decide +kernel
theorem c814trr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814trr.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258867) c814trl c814trr (by decide +kernel) c814trl_closed c814trr_closed
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 2) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 14999907217
noncomputable def c815tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c5b6a5a935b37da96a4d7cde000f0b4004da96a4500123c5a9140005a962014c5a000f0b66f58000180000000006022d580001800000000c805b378003c2d
noncomputable def c815tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8b674b52cfa6f9d2d4b3e02634b52cd8098e2d4b36026201e2cd800052c430200014b52c99f378f16a4d4c5a3c5a935b378f16a4d00000190c0800062d4b26
noncomputable def c815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145296935501) c815tll c815tlr
noncomputable def c815trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x134b1226e2d9da967d30262000da4c098da966930012019226c00058864834c5a000163e6f98078b3e9be78b52cfa2d98078b3e0000321920df37800058f
noncomputable def c815trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f3780789db9be6000df8db37e2d49db7cdf8b5276db3780789db6cdf4b5276df37d2d49db8b663c59f4e6f98f167d34c5b4b5276d316e2d49db
noncomputable def c815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678409750483) c815trl c815trr
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394950552382) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x781e2d6a5b16a52d4a58801900018000), (unpackWindows 8 3 5 0x9be716cc098be6f6cde98b40048000), c815t⟩
theorem c815tll_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tll.values = true := by
  decide +kernel
theorem c815tlr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tlr.values = true := by
  decide +kernel
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145296935501) c815tll c815tlr (by decide +kernel) c815tll_closed c815tlr_closed
theorem c815trl_closed : every (GhostNGram.checkLocal c815M c815S 2) c815trl.values = true := by
  decide +kernel
theorem c815trr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815trr.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678409750483) c815trl c815trr (by decide +kernel) c815trl_closed c815trr_closed
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 2) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394950552382) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 15003107217
noncomputable def c816tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x26201da8da3398076a3e00014a50c080005294a2600016a528993168003b2d9cde000ecb66f58000180000000006022d580001800000000c8040000064302
noncomputable def c816tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c663b5293a3398ed4a4e4c676a5293a339da94a4e9ce76a5293a339d294a4e9ce74a52938098d294a4e00134a529180048ed4a464c674a52938098da94a4e
noncomputable def c816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695495117374) c816tll c816tlr
noncomputable def c816trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ce74a5274e739d2949d300136a5226c098d2949d34c674a5274c09880036930012019226d316800058f0000321920c00052864839cde000163c004d29489b
noncomputable def c816trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ce6000df6e73980037db4c6601da74e33980769d39ce601da74d3198ed49d38ce63b5274e739da949d34c676a5274e339da949d302623b5274e7398ed49d3
noncomputable def c816tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41031387603) c816trl c816trr
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695510182478) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d876a5a94a52801900018000), (unpackWindows 8 3 5 0x9ce719cd31981319cde98b40048000), c816t⟩
theorem c816tll_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tll.values = true := by
  decide +kernel
theorem c816tlr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tlr.values = true := by
  decide +kernel
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695495117374) c816tll c816tlr (by decide +kernel) c816tll_closed c816tlr_closed
theorem c816trl_closed : every (GhostNGram.checkLocal c816M c816S 2) c816trl.values = true := by
  decide +kernel
theorem c816trr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816trr.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41031387603) c816trl c816trr (by decide +kernel) c816trl_closed c816trr_closed
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 2) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695510182478) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 15006307217
noncomputable def c817tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbc5637bdfc2f1580037f0bc5601bdfc009d8dfcae0000000006026d58000180027601f2b8009dbdfcae0
noncomputable def c817tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x190c080048f95e6d0012fe579b53788defe2d0000000c8053368003e2d4de201bf8b5378bdefe2d
noncomputable def c817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3235651713008) c817tll c817tlr
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x26efe563cc004f2bcbe3026e3e563cd378bdfc5d74de201f175d3788dfc5d70012fe6377c004806499b4cda000163c09980036930000321920c099807cc36026e37f311809bbdfcc4600015e6120c0048f98dcf
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 120310822) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xe578f7f06fe007c7f2a3e55ef78def00de01900018000), (unpackWindows 6 3 5 0x9b81334de299b40048000), c817t⟩
theorem c817tll_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tll.values = true := by
  decide +kernel
theorem c817tlr_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tlr.values = true := by
  decide +kernel
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3235651713008) c817tll c817tlr (by decide +kernel) c817tll_closed c817tlr_closed
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 2) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 120310822) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 15015907217
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f0ccccf0f3fccf8333e3ccf80c33fc337f0c13c33400c1000c3f0303c3040302
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 2) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 15022307217
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cff03f0cccff33e030ccf0f30ccfbf0cd00c0800c1000c3f0303c334f33e
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 2) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 15031907217
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1316e2efc4d00000190c093168003c2d00123c5e914004bf17a458b66fc5df400000003201000000006022d580001808b663c5df400005e97201
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4d2e489b4c5b8bd277c098800369302637a5da4c004806489b0000321920c0005c8648300018bd2e980988078bb6026377e2ed9316800058f
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86917890) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x177e003c3f171e2f7a5f17a62efa5c801900018000), (unpackWindows 4 3 5 0x26298b40048000), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 2) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86917890) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part134
