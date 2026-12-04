import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def c821M : Machine 4 := unpackMachine4 14977515237
noncomputable def c821tllll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x4d934a0000032970a28a2800035ca5c64d28a0000032970a28a2800000ca5c34a28a0000032970964d2800000ca5c34a28a000000283136d53400000030028a28a0000002830d28a280000003000000000000000c00a28a2800000030025b54d0000000c01934a28000000a0c
noncomputable def c821tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x2593400d75ca5c29364d0035d72970964d2800d75ca5c34a28a0035d72971934a2800d75ca5c4d934a0035d72970a4d93400035ca5c35364d0000d72971364d2800035ca5c64d28a0000d72970964d2800035ca5c00964d0000d72970a28a2800d75ca5c
noncomputable def c821tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 948186392204528220) c821tllll c821tlllr
noncomputable def c821tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x4d934a5d75d7297002593575d75ca5c64d28a5d75d72970a28a2975d75ca5c34a28a5d75d72970964d2975d75ca5c29364d0d75d72971364d2835d75ca5c00964d0d75d72971934a2835d75ca5c28a28a0d75d72970d28a2835d75ca5c25934a0d75d72970d4d93435d75ca5c
noncomputable def c821tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1934a7400d75d77825935d0035d75de0a28a7400d75d77864d4dd0000d75de000007400d75d77834a29d0035d75de000097400035d77828a4dd0000d75de0a4db7400000d77835364d5d75d72970025b7400000d7783536dd0000035de0d2937400035d778
noncomputable def c821tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 742411517025438300) c821tllrl c821tllrr
noncomputable def c821tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 958584199012797020) c821tlll c821tllr
noncomputable def c821tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x3536610d75d75de000007575d75d7780096610d75d75de0d2937435d75d77864d4dd0d75d75de0a4d98435d75d7784d935d0d75d75de1934a7435d75d77825935d0d75d75de0a28a7435d75d77800001d0d75d75de000097435d75d77834a29d0d75d75de0a2937435d75d778
noncomputable def c821tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xc40128a28a00000338a4a4d98575d75d77864d4dd5d75d75de002598575d75d7783536615d75d75de1364d7575d75d77828a4dd5d75d75de1934a7575d75d77828a29d5d75d75de0d28a7575d75d77825935d5d75d75de0d2937575d75d778
noncomputable def c821tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 166401485952888) c821tlrll c821tlrlr
noncomputable def c821tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1934a4c00d75de752593530035d779d4a28a4c00d75de7564d4db0000d779d400002400d75de7534a2930035d779d400096c00035de7528a4db0000d779d4a4db5400000de3564d28a00000338a4025b5400000de353536d500000378d4d2936c00035de75
noncomputable def c821tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xa28a2975d75de7534a28a5d75d779d400000175d75de7529364d0d75d779d4d4d93435d75de750000095d75d779d4964d2835d75de754d934a0d75d779d4d28a2835d75de750000000d75d779d4a28a2835d75de7564d28a0d75d779d402593435d75de75
noncomputable def c821tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1397475705716334197) c821tlrrl c821tlrrr
noncomputable def c821tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 948186392201055785) c821tlrl c821tlrr
noncomputable def c821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1397478454495401848) c821tll c821tlr
noncomputable def c821trlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x34a4d95d75d77a1593536575d75de850002595d75d77a14964d4d75d75de754d93535d75d779d4a2936575d75de8534a2935d75d779d4d4d93575d75de7528a2935d75d779d402593575d75de7525934a5d75d779d5364d2975d75de7529364d5d75d779d5934a4d75d75de75
noncomputable def c821trllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x24000311b1b0000000d75de749cd4db54000000d0f0096d5000000343ca4db54000000d0f00025b000003544d364d2800033902a000000003106240d934a2800033902a28a28a0000ce40a8d28a2800033902a25934a0000ce40a800000175d778903
noncomputable def c821trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 3212802) c821trlll c821trllr
noncomputable def c821trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x964d2975d77932b4d934a5d75de4cacd28a2975d77932b35364d0033904caca28a2975d77932b64d28a5d75de4cad364d2800ce4132b00964d0033904cad934a2800ce4132b28a28a0033904cacd28a2800ce4132b25934a0033904caca4d93400ce4132b
noncomputable def c821trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1934a4c000339b432593530000ce6d0ca28a4c000339b4334a4db00000354ed93536c00000d53b34a2930000ce6d0cd2936575d77a13764d4d95d75de84dc00096575d77a13729364d5d75de4cacd4d93575d77932b28a4d95d75de84dca2936c00000d53b
noncomputable def c821trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 10576577577849643) c821trlrl c821trlrr
noncomputable def c821trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 100352367911) c821trll c821trlr
noncomputable def c821trrll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x4d934a5d75de753c02593575d779d4f64d28a5d75de753ca28a2975d779d4f34a28a5d75de753c964d2975d779d4f29364d0d75de753d364d2835d779d4f00964d0d75de753d934a2835d779d4f28a28a0d75de753cd28a2835d779d4f25934a0d75de753cd4d93435d779d4f
noncomputable def c821trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xd2936435d75cd5f64d4d90d75d7357c00096435d75cd5f34a4d90035d7357d93536400d75cd5f28a4d90d75d7357d93536c000379d570002590035d7357ca2936c000379d5735364d5d75de753c00096c000379d5734a4db0000de755ca2936400d75cd5f
noncomputable def c821trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 742411517025557839) c821trrll c821trrlr
noncomputable def c821trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xd28a4c00d779d6f64d2930035de75bc00002400d779d6f2593535d75de759d364d4d75d779d6728a2930035de75bca28a4d75d779d6734a2935d75de759d93536575d75cd5f28a4d95d75d7357cd2936575d75cd5f0000095d75de759d934a4d75d779d67
noncomputable def c821trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x964d4d75d75d97b4d93535d75d765ecd28a4d75d75d97b0000095d75d765eca28a4d75d75d97b64d2935d75d765ed934a4c35d75d97b2593530d75d765eca28a4c35d75d97b4d93530035de75bc00002435d75d97b34a2930d75d765ed364d4c35d75d97b
noncomputable def c821trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 676899765337169263) c821trrrl c821trrrr
noncomputable def c821trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 165301974322527) c821trrl c821trrr
noncomputable def c821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1397475705493887811) c821trl c821trr
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1816255320728919669) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 6 0x5d75d70d75d70035d70000d70000ce0000c4000003000000), (unpackWindows 26 4 6 0x64d4db34a4db28a4db00025b64d4d934a4d928a4d90002593536d52936d50096d54d935325935364d29334a29328a29335364d29364d00964d4d934a25934a64d28a34a28a28a28a000009000000), c821t⟩
theorem c821tllll_closed : every (GhostNGram.checkLocal c821M c821S 3) c821tllll.values = true := by
  decide +kernel
theorem c821tlllr_closed : every (GhostNGram.checkLocal c821M c821S 3) c821tlllr.values = true := by
  decide +kernel
theorem c821tlll_closed : every (GhostNGram.checkLocal c821M c821S 3) c821tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 948186392204528220) c821tllll c821tlllr (by decide +kernel) c821tllll_closed c821tlllr_closed
theorem c821tllrl_closed : every (GhostNGram.checkLocal c821M c821S 3) c821tllrl.values = true := by
  decide +kernel
theorem c821tllrr_closed : every (GhostNGram.checkLocal c821M c821S 3) c821tllrr.values = true := by
  decide +kernel
theorem c821tllr_closed : every (GhostNGram.checkLocal c821M c821S 3) c821tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 742411517025438300) c821tllrl c821tllrr (by decide +kernel) c821tllrl_closed c821tllrr_closed
theorem c821tll_closed : every (GhostNGram.checkLocal c821M c821S 3) c821tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 958584199012797020) c821tlll c821tllr (by decide +kernel) c821tlll_closed c821tllr_closed
theorem c821tlrll_closed : every (GhostNGram.checkLocal c821M c821S 3) c821tlrll.values = true := by
  decide +kernel
theorem c821tlrlr_closed : every (GhostNGram.checkLocal c821M c821S 3) c821tlrlr.values = true := by
  decide +kernel
theorem c821tlrl_closed : every (GhostNGram.checkLocal c821M c821S 3) c821tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 166401485952888) c821tlrll c821tlrlr (by decide +kernel) c821tlrll_closed c821tlrlr_closed
theorem c821tlrrl_closed : every (GhostNGram.checkLocal c821M c821S 3) c821tlrrl.values = true := by
  decide +kernel
theorem c821tlrrr_closed : every (GhostNGram.checkLocal c821M c821S 3) c821tlrrr.values = true := by
  decide +kernel
theorem c821tlrr_closed : every (GhostNGram.checkLocal c821M c821S 3) c821tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1397475705716334197) c821tlrrl c821tlrrr (by decide +kernel) c821tlrrl_closed c821tlrrr_closed
theorem c821tlr_closed : every (GhostNGram.checkLocal c821M c821S 3) c821tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 948186392201055785) c821tlrl c821tlrr (by decide +kernel) c821tlrl_closed c821tlrr_closed
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 3) c821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1397478454495401848) c821tll c821tlr (by decide +kernel) c821tll_closed c821tlr_closed
theorem c821trlll_closed : every (GhostNGram.checkLocal c821M c821S 3) c821trlll.values = true := by
  decide +kernel
theorem c821trllr_closed : every (GhostNGram.checkLocal c821M c821S 3) c821trllr.values = true := by
  decide +kernel
theorem c821trll_closed : every (GhostNGram.checkLocal c821M c821S 3) c821trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 3212802) c821trlll c821trllr (by decide +kernel) c821trlll_closed c821trllr_closed
theorem c821trlrl_closed : every (GhostNGram.checkLocal c821M c821S 3) c821trlrl.values = true := by
  decide +kernel
theorem c821trlrr_closed : every (GhostNGram.checkLocal c821M c821S 3) c821trlrr.values = true := by
  decide +kernel
theorem c821trlr_closed : every (GhostNGram.checkLocal c821M c821S 3) c821trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 10576577577849643) c821trlrl c821trlrr (by decide +kernel) c821trlrl_closed c821trlrr_closed
theorem c821trl_closed : every (GhostNGram.checkLocal c821M c821S 3) c821trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 100352367911) c821trll c821trlr (by decide +kernel) c821trll_closed c821trlr_closed
theorem c821trrll_closed : every (GhostNGram.checkLocal c821M c821S 3) c821trrll.values = true := by
  decide +kernel
theorem c821trrlr_closed : every (GhostNGram.checkLocal c821M c821S 3) c821trrlr.values = true := by
  decide +kernel
theorem c821trrl_closed : every (GhostNGram.checkLocal c821M c821S 3) c821trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 742411517025557839) c821trrll c821trrlr (by decide +kernel) c821trrll_closed c821trrlr_closed
theorem c821trrrl_closed : every (GhostNGram.checkLocal c821M c821S 3) c821trrrl.values = true := by
  decide +kernel
theorem c821trrrr_closed : every (GhostNGram.checkLocal c821M c821S 3) c821trrrr.values = true := by
  decide +kernel
theorem c821trrr_closed : every (GhostNGram.checkLocal c821M c821S 3) c821trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 676899765337169263) c821trrrl c821trrrr (by decide +kernel) c821trrrl_closed c821trrrr_closed
theorem c821trr_closed : every (GhostNGram.checkLocal c821M c821S 3) c821trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 165301974322527) c821trrl c821trrr (by decide +kernel) c821trrl_closed c821trrr_closed
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 3) c821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1397475705493887811) c821trl c821trr (by decide +kernel) c821trl_closed c821trr_closed
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 3) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1816255320728919669) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 14977515337
noncomputable def c822tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c3fc3ff00030cf000c3c30fcc3cf0
noncomputable def c822tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf337fcc3c33f0cf3300c1
noncomputable def c822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c822tll c822tlr
noncomputable def c822trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cccf33fcccc33ff3430200cfc33
noncomputable def c822trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33f3fcfff3f0fcf3f
noncomputable def c822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c822trl c822trr
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c822t⟩
theorem c822tll_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tll.values = true := by
  decide +kernel
theorem c822tlr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tlr.values = true := by
  decide +kernel
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c822tll c822tlr (by decide +kernel) c822tll_closed c822tlr_closed
theorem c822trl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822trl.values = true := by
  decide +kernel
theorem c822trr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822trr.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c822trl c822trr (by decide +kernel) c822trl_closed c822trr_closed
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 14977515457
noncomputable def c823tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x13b00eb5af0026ff00075af00001b00eb5af00273b00003af0026ef1d6b55d4026efad6b55d40013b00075af0026ef000755d44ddf11d6b5ab04ddf1ad6b5ab04ddf100075ab000000000001804e66f000001804ddf100003ab04ddf100eb5ab0026ef00eb55d4
noncomputable def c823tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x4ddeb1d6b56554ddeb000756554ddeb00eb5655026efad6b5e45026ef00eb5e45026ef1d6b5e454ddeb000036550273300003e3d026ffad6b5af000000000032010001bad6b5af00001b1d6b5af00013b1d6b5af0026ff1d6b5af00013bad6b5af0026ef00075e45
noncomputable def c823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 42876673940208) c823tll c823tlr
noncomputable def c823trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1d6bcda700139000039930000900064c9b00000ad6bc48300000000643020000000c86483027330000078f001371d6b5e7d00009ad6b5e6d0013700eb5e7d000091d6b5e6d0013900075e6d0000900eb5e6d000001d6b5e6d00000ad6b5e6d00137ad6b5e7d
noncomputable def c823trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x9ad6b5bf30000900ebcde7000091d6b5bf3000091d6bcddf001371d6b57d700137ad6b57d700009ad6bcddf001390007cdcf001371d6bcfbf00137ad6bcfbf026efad6ac8af026ef0006c8af026ef00eac8af026ef1d6ac8af0013700ebcfbf0013700eb57d7
noncomputable def c823tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2909523367) c823trl c823trr
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1369904203388501) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0xad6b51d6b500eb500075000640000300000), (unpackWindows 6 4 5 0x1390013702733026ef0000900000), c823t⟩
theorem c823tll_closed : every (GhostNGram.checkLocal c823M c823S 3) c823tll.values = true := by
  decide +kernel
theorem c823tlr_closed : every (GhostNGram.checkLocal c823M c823S 3) c823tlr.values = true := by
  decide +kernel
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 3) c823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 42876673940208) c823tll c823tlr (by decide +kernel) c823tll_closed c823tlr_closed
theorem c823trl_closed : every (GhostNGram.checkLocal c823M c823S 3) c823trl.values = true := by
  decide +kernel
theorem c823trr_closed : every (GhostNGram.checkLocal c823M c823S 3) c823trr.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 3) c823tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2909523367) c823trl c823trr (by decide +kernel) c823trl_closed c823trr_closed
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 3) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1369904203388501) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 14977515537
noncomputable def c824tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c0fc0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c824tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03043c13334ffc33f3cfc0ff3ffc
noncomputable def c824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c824tll c824tlr
noncomputable def c824trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f0cc3333ccc0333f37fcd0c08c33
noncomputable def c824trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3ffc3ff3ccff3ffcc33f
noncomputable def c824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c824trl c824trr
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c824t⟩
theorem c824tll_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tll.values = true := by
  decide +kernel
theorem c824tlr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tlr.values = true := by
  decide +kernel
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c824tll c824tlr (by decide +kernel) c824tll_closed c824tlr_closed
theorem c824trl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824trl.values = true := by
  decide +kernel
theorem c824trr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824trr.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c824trl c824trr (by decide +kernel) c824trl_closed c824trr_closed
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 14977531277
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff03f030ccf033fc0cc3333f0008f0fdfc3f7f00c000c3f030003040302
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 2) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 14977531337
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x304cfd3c33f0cf33000c3033f3000c3c30f3c3c0c
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf33fccfcf300ccc333ff7ffd0c0bc33
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 14977531477
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03ffc0fc333300c080c333c3ccf0fdfc3f7f03c000c3f03000307f002
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 14977531537
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c1fff00c10ff0cfcf3f0ffcf0f03f0ffc3f3000c3c30f3c3f3c
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcff33f3cfc3ff0cc03330cfffdf3f4ffd0c08f33
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 14983939217
noncomputable def c829tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc07001f0073013cc3f3000c0c30f0c3cf0
noncomputable def c829tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f7c3dc307cc130f4f3d
noncomputable def c829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c829tll c829tlr
noncomputable def c829trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc38c0ef038f0e0c08f02fff4c02f00bf02
noncomputable def c829trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f00fcc3ff0fff3330cfc333ccfcf3
noncomputable def c829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c829trl c829trr
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c829t⟩
theorem c829tll_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tll.values = true := by
  decide +kernel
theorem c829tlr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tlr.values = true := by
  decide +kernel
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c829tll c829tlr (by decide +kernel) c829tll_closed c829tlr_closed
theorem c829trl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829trl.values = true := by
  decide +kernel
theorem c829trr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829trr.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c829trl c829trr (by decide +kernel) c829trl_closed c829trr_closed
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 14987139217
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30023ff7ffd33f7c3dfcf7cfd0307c01fc07f3000c3c30f3c3cc1
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fff3ffccfc333ccfcf300ccf0efc38c0ecc0b0c2f038c33
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 14990339217
noncomputable def c831tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c1f307c01fc040c13cc3f3000c0c30f0c3cf0
noncomputable def c831tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0bcfd3ff7ffd03f70fdf0f4f3dfcf4cfd
noncomputable def c831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c831tll c831tlr
noncomputable def c831trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33cccc033c0ccc33f038f0e3c0bf02303bf0e
noncomputable def c831trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3ff3cc03ffccf0f333cf03f
noncomputable def c831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c831trl c831trr
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c831t⟩
theorem c831tll_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tll.values = true := by
  decide +kernel
theorem c831tlr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tlr.values = true := by
  decide +kernel
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c831tll c831tlr (by decide +kernel) c831tll_closed c831tlr_closed
theorem c831trl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831trl.values = true := by
  decide +kernel
theorem c831trr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831trr.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c831trl c831trr (by decide +kernel) c831trl_closed c831trr_closed
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 14999939217
noncomputable def c832tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04c01f007cf000c3c30fcc0001
noncomputable def c832tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7f3d33f4c3d0307cc100f7c3d
noncomputable def c832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c832tll c832tlr
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffcf3f0fcf3330cfc33fccff0ef038f0e003bffd00083023038033
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c832t⟩
theorem c832tll_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tll.values = true := by
  decide +kernel
theorem c832tlr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tlr.values = true := by
  decide +kernel
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c832tll c832tlr (by decide +kernel) c832tll_closed c832tlr_closed
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 15003139217
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd33f7c3dfcf7cfd0307c01fc07f3000c3c30f3c3cc1
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fff3ffccfc333ccfcf300ccf0efc38c0e0c0800ef038c33
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 15006339217
noncomputable def c834tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc07cf0f004f3000c0c30f0c3f30
noncomputable def c834tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f4f3df304c3df0f7f3d
noncomputable def c834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c834tll c834tlr
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcc3ff0ffcf33ccff3300fcc33fc38033f03bffd0c08c0e3c3bc33
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c834t⟩
theorem c834tll_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tll.values = true := by
  decide +kernel
theorem c834tlr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tlr.values = true := by
  decide +kernel
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c834tll c834tlr (by decide +kernel) c834tll_closed c834tlr_closed
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 15012739217
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd3ff7f3df307c3d33f7c01fc07f3000c3c30f3c00c1
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfff33f0ccf33f3cff3e00cfc3e0c08c3e3cf8c33
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 15015939217
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd3ff7f3df307c3d33f7c01fc07f3000c3c30f3c00c1
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfff33f0ccf33f3cff3e00cfc3e0c08c3e3cf8c33
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 15019139217
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0bffdf00bcfdfcf4cfd3ff7cc1fc040c1f3c0030f0c3f30f007c3d
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3ff3ccf33fcccc3f30cff3e00cfc3ef308c3e3cfbc33
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 15022339217
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd3ff7f3df307c3d33f7c01fc07f3000c3c30f3c00c1
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfff33f0ccf33f3cff3e00cfc3e0c08c3e3cf8c33
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 15031939217
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfd03f4cfd3cf4c3df0f7f3d0307c01fc07f3000c3c30f3c3cc1
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fff3ffccfc333ccfcf300ccf3efcf8c3efff4302f0f8c33
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 14983947217
noncomputable def c840tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30703dc0073010307f3033c3c3000c0c303cc3cf0
noncomputable def c840tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c08ffdfff4c02f3f43fd03f70fd33f73fd
noncomputable def c840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c840tll c840tlr
noncomputable def c840trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cff0e333bcce303bc0e3c0bf023308f0e
noncomputable def c840trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333ffcfcc3ff0fc33ff3cc03ff0ccf33fccf03f
noncomputable def c840tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c840trl c840trr
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c840t⟩
theorem c840tll_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tll.values = true := by
  decide +kernel
theorem c840tlr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tlr.values = true := by
  decide +kernel
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c840tll c840tlr (by decide +kernel) c840tll_closed c840tlr_closed
theorem c840trl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840trl.values = true := by
  decide +kernel
theorem c840trr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840trr.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c840trl c840trr (by decide +kernel) c840trl_closed c840trr_closed
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 14987147217
noncomputable def c841tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40c1c3040fd3cc3f3000c0c30f0c3cf0
noncomputable def c841tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308f02fc080c2c0083023ff7ffd000b302
noncomputable def c841tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c841tll c841tlr
noncomputable def c841trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc333c3bf0e303bc0ecc3bcce
noncomputable def c841trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcff03f30ffc3f33cfcf3ccccf33fccc03f
noncomputable def c841tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c841trl c841trr
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c841t⟩
theorem c841tll_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tll.values = true := by
  decide +kernel
theorem c841tlr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tlr.values = true := by
  decide +kernel
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c841tll c841tlr (by decide +kernel) c841tll_closed c841tlr_closed
theorem c841trl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841trl.values = true := by
  decide +kernel
theorem c841trr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841trr.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c841trl c841trr (by decide +kernel) c841trl_closed c841trr_closed
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 14990347217
noncomputable def c842tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7cf003070c13cc3f3000c0c30f0c0cf0
noncomputable def c842tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303b3023c0bf023ff7ffdf3f43fdcff4302
noncomputable def c842tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c842tll c842tlr
noncomputable def c842trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc33f0cf333f3380333c3bf0e333b033
noncomputable def c842trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3fccfcf3f00ff03fc3cccf3f3ccc3f
noncomputable def c842tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c842trl c842trr
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c842t⟩
theorem c842tll_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tll.values = true := by
  decide +kernel
theorem c842tlr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tlr.values = true := by
  decide +kernel
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c842tll c842tlr (by decide +kernel) c842tll_closed c842tlr_closed
theorem c842trl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842trl.values = true := by
  decide +kernel
theorem c842trr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842trr.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c842trl c842trr (by decide +kernel) c842trl_closed c842trr_closed
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 14999947217
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x302fff7c02f3f7f3d33f4ffdf0f40c130f7f3000c3c30f3c0f3d
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fff33f3cfc3ff0cc03330cff0ef30bc0ef338f33
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 15003147217
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0800e3ff7ffd00080c133f7f3000c3c30f3c3cfd
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f3ccff33f3cc03330cff0ef038f0ef33bc33
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 15006347217
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302f03bcfd3ff7ffdf3c00c100c3c30fcc0cfd
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcf330ffc3ff0ccf33f33803330cff33
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 15012747217
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc0fff03e030cc33333c3f7f0fd000c3f030003040302
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 2) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 15015947217
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0bffdf00bcfdfcf4cfd3ff7cc1fc040c1f3c0030f0c3f30f007c3d
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cffcf33ccff3330fcc33f3f80333cfbcc230fbc3efcfbc33
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 15019147217
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f02f30bc023ff7ffd0c080c133f7f3000c3c30f3c3cfd
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff3ccc3ff0ffc333ccc033fcfbcfe30cff33
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 15022347217
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0bcfd3ff7ffdf3c00c100c3c30fcc0cfd
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f30cfc33fcfbcfe00ccf33
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 15031947217
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0bcfd3ff7ffdf3c00c100c3c30fcc0cfd
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f30cfc33fcfbcfe00ccf33
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 14977555217
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fc0c330ccccf0f33c3f7f0fd000c3f030003040302
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 14977571237
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c080302c0c08f0fd0030700c1fc3f4f3cc0cf3333cc303300030fc0c3000cf0333f3cc
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f3c3cff0f33cccc3333ccccff3333f0cc3c33cf0cccc33030cf0c33f30cffc33
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246530) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 2) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246530) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 14977571257
noncomputable def c853tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf033f0c0fc0ff0ffc3f3033c3c3000c0c303cc3cf0
noncomputable def c853tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf40fd0f073c1c0f73010307fcc0f30fccc0070c1
noncomputable def c853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c853tll c853tlr
noncomputable def c853trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc08033f0083023c08ffdfff43fd33f7cfdcff4c02
noncomputable def c853trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcc3ff0fff3ff3cfff3f0ccf33fccc03f
noncomputable def c853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c853trl c853trr
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c853t⟩
theorem c853tll_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tll.values = true := by
  decide +kernel
theorem c853tlr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tlr.values = true := by
  decide +kernel
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c853tll c853tlr (by decide +kernel) c853tll_closed c853tlr_closed
theorem c853trl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853trl.values = true := by
  decide +kernel
theorem c853trr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853trr.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c853trl c853trr (by decide +kernel) c853trl_closed c853trr_closed
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 14977571297
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f7f3cc00304f0fd0cf3333cc000c3f030cc030f3cc
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03fcf0f3fc0fcc0fffc0cc0c33300cf30333c0cc3333
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 2) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 14977571337
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff303cc3f33f0c0c30f0cf330c0cffc000cfcc0030f0c0330f3c3c0c
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffff3fccfcf3f0ffc3300ccc33fff4cfdf3f4ffd0c08f33
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 14977571357
noncomputable def c856tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffc3c0cfc300f000c3c30fcc3cf0
noncomputable def c856tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03043c130f7fccf3303cc3f30301
noncomputable def c856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c856tll c856tlr
noncomputable def c856trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fff40020c0bcfd3cf7f3d33f4ffd
noncomputable def c856trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf3f0ccf33fccfff3
noncomputable def c856tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c856trl c856trr
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c856t⟩
theorem c856tll_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tll.values = true := by
  decide +kernel
theorem c856tlr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tlr.values = true := by
  decide +kernel
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c856tll c856tlr (by decide +kernel) c856tll_closed c856tlr_closed
theorem c856trl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856trl.values = true := by
  decide +kernel
theorem c856trr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856trr.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c856trl c856trr (by decide +kernel) c856trl_closed c856trr_closed
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 14977571397
noncomputable def c857tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0c0fc0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c857tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f04cfdf3f7fccf3303cc3f300c1
noncomputable def c857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c857tll c857tlr
noncomputable def c857trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cccf33fcccc33fff430200cfc33
noncomputable def c857trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3ffc3f3fcfff330fc33f
noncomputable def c857tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c857trl c857trr
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c857t⟩
theorem c857tll_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tll.values = true := by
  decide +kernel
theorem c857tlr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tlr.values = true := by
  decide +kernel
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c857tll c857tlr (by decide +kernel) c857tll_closed c857tlr_closed
theorem c857trl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857trl.values = true := by
  decide +kernel
theorem c857trr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857trr.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c857trl c857trr (by decide +kernel) c857trl_closed c857trr_closed
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 14977571437
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x304cfd3ff3cfc0ff3ffcfcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cc3023ff7ffd00cff33
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 14977571457
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc0fc0c33fc3f403020cccff3fc0030433fc000c3f0303cff0f0fd
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 2) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 14977571497
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd33f7cfdfff03fc3ff00c1fcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff3ccf33fcccc330c08033f0cfff3
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 14977571537
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c1fff00c10ff0cfcf3f0ffcf0f03f0ffc3f3000c3c30f3c3f3c
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcff33f3cfc3ff0cc03330cfffdf3f4ffd0c08f33
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 14977571557
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03043c13ff3cfc0ff3ffcf0f03f0ffc3f3000c3c30f3c3f3c
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcff33f3cfc3ff0cc03330cfffd0ff4ffd0c08f33
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 14977571597
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff4cfdf3f7ffc0ff0ffc0304cfcf0f3f3cf3c0030f0c3f30ffc3cfc
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fff3ff3fc3f3fccfcf3f0cc30200ccc333ccfff3
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part134

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def c864M : Machine 4 := unpackMachine4 14977579337
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03043c1f330f0cfc33fcc3033ff00033f3000c3c30f3c3c0c
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcff33f3cfc3ff0cc03330cfffd0ff4ffd0c08f33
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 14977579357
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4f3dfcf4c3d03043c1f0f7cccf033f0cf3c0030f0c3f30ffc3fcc
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffff3fccfcf3f0ffc3300ccc33fff7cfd0ff4ffd0c08f33
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 14977579397
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffdf3f43fd0f07fcc0304cfdfc33ff0f033f3000c3c30f3c3ccc
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cfcc3ff0fff3ff3ccf33fcccc330c08033f0cfff3
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 14977579437
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd0f07ffc0304cfdfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc033fff430230cff33
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 14977579457
noncomputable def c868tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1bce72953778003dadbbeb36ee390000000320100019ce4806efa8f798e4bbeadde6392efae7398e400000000602ef58000180bbebbce6392efa807b8e4
noncomputable def c868tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4ddfb9b77540048f79cdd4dde39b7755377b66ddd54ddf99b7756efaef336c5bbea3dcdb16efacdb36c5026f36ef2f6efa80736c5bbeb9ccdb16efab7736c5
noncomputable def c868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41742220477) c868tll c868tlr
noncomputable def c868trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7d63b9b67b400000643027d6239b67b5f58b66d9ed7d6399b67b5f58807b9e57d6336ee795f588f799e57d639ce6795f58ef399e57d62dde6795f5880039ed
noncomputable def c868trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4dde3de6b9d377b779ae700139c92e6d377e739ae74ddfbce6b9c09be739793026fbce5e4d377800058f0000321920c0006486483026e000de4c0048064b9b
noncomputable def c868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108151554) c868trl c868trr
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1266130141) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0x9b7601edbbc8f79de739ce5bb98f73de679cce6d98073dcdb99b5b368e6dce4801900018000), (unpackWindows 5 3 5 0x137bbea9bbc0048000), c868t⟩
theorem c868tll_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tll.values = true := by
  decide +kernel
theorem c868tlr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tlr.values = true := by
  decide +kernel
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41742220477) c868tll c868tlr (by decide +kernel) c868tll_closed c868tlr_closed
theorem c868trl_closed : every (GhostNGram.checkLocal c868M c868S 2) c868trl.values = true := by
  decide +kernel
theorem c868trr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868trr.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108151554) c868trl c868trr (by decide +kernel) c868trl_closed c868trr_closed
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 2) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1266130141) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 14977579497
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd0f07ffc0304cfdfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc033fff430230cff33
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 14977579537
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40c10f04ffcf3f03fcfff3f3cffc3c3cf3c0030f0c3f300fc0cfc
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcff33f3cfc3ff0cc03330cfffd0ff4ffd0c08f33
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 14977579557
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd0f07ffc0304cfdfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc033fff430230cff33
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 14977579597
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffdf3f43fd0f07ffc0304cfdfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff3ccf33fcccc330c08033f0cfff3
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 14987187217
noncomputable def c873tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30302fc3f4000200c0b00c1000c3f03000304f0fd
noncomputable def c873tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccf38f3cefcf3bc0cef0c0b000e3033833ce
noncomputable def c873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c873tll c873tlr
noncomputable def c873trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c33330cfcc330f0cc0c330c0ccf033fc0cf0c33
noncomputable def c873trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fcf0f3fc3ccf333ff0cc3333ccccff333
noncomputable def c873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c873trl c873trr
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c873t⟩
theorem c873tll_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tll.values = true := by
  decide +kernel
theorem c873tlr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tlr.values = true := by
  decide +kernel
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c873tll c873tlr (by decide +kernel) c873tll_closed c873tlr_closed
theorem c873trl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trl.values = true := by
  decide +kernel
theorem c873trr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trr.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c873trl c873trr (by decide +kernel) c873trl_closed c873trr_closed
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 2) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 14999987217
noncomputable def c874tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b57ee7b9e00000000c805b57de7b9e06d5e01ee781317de7b9e04c5fb9ee781317ef179e06d5fbc5e781317df179e0000000006022d580001806d5f7c5e781317807b9e0
noncomputable def c874tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6430200017c10c0a2dacf73dbd8b6a3dcf6f4098cf73dbd00123de2f14098e2f3dbd8b6b8bcf6f53168003dad00018be2e940004f78ba502633de2ed40988f73dbd
noncomputable def c874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103776769) c874tll c874tlr
noncomputable def c874trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1316800058f0262000da4c00060864834c5bb9ef1580000c8648300018b9920c004de7bc460013b9ef118098807bc360001bc5cc080006f17c260013bc5f119316de7bc56
noncomputable def c874trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c5b7c5eb8d316ef17ae38b6a3de1f7c098cf787df8b6b3de1f7c098e2f87df8b6b8be1f7c004df1789b0012019226c004df0489b0013bc5e26c0988f787df
noncomputable def c874tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41040184979) c874trl c874trr
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99709698) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1b9eef3d807b9ef03de317c6f17be2f3dcc7b9e2f3be0801900018000), (unpackWindows 5 3 5 0x45b5026298b40048000), c874t⟩
theorem c874tll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tll.values = true := by
  decide +kernel
theorem c874tlr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlr.values = true := by
  decide +kernel
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103776769) c874tll c874tlr (by decide +kernel) c874tll_closed c874tlr_closed
theorem c874trl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trl.values = true := by
  decide +kernel
theorem c874trr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trr.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41040184979) c874trl c874trr (by decide +kernel) c874trl_closed c874trr_closed
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 2) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99709698) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 15015987217
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc0fc0c333cffbf3fe0cccff0fd00c0800c1000c3f0303c3f433fe
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 2) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 15019187217
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fefc0080302fc0f8f0fd000c3f03000307f0fd
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fcf0f33c0fc0c330cff8f3fefcff83333
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 2) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 14977595337
noncomputable def c877tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03000c3033cf000c3c30fcc3ff0
noncomputable def c877tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7fcc0307ccc3c33f0c3330fcc
noncomputable def c877tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c877tll c877tlr
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffff3fffcfc3ff3fff33f0ccf3300ccffdfff430230cfcf3
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c877t⟩
theorem c877tll_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tll.values = true := by
  decide +kernel
theorem c877tlr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tlr.values = true := by
  decide +kernel
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c877tll c877tlr (by decide +kernel) c877tll_closed c877tlr_closed
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 14977595537
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40c10f04ffcf3f03fcfff3f3cffc3c3cf3c0030f0c3f300fc0cfc
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffff3fffcfc3ff3fff33f0ccf3300ccffdfff430230cfcf3
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 16263843217
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc08c02f00bcc103070c10008f010c0730130040300007001f007f01
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcc3ff0ffcf33ccff3300fcc33fc38033f03bf020038c0e3c3bc33
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 16267043217
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038302cc0b0c20307cc100c3c01fc07002
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f30cfc333c3bf0e00ccf33
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 16270243217
noncomputable def c881tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3040c1c304f0100c0c01f007f01
noncomputable def c881tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c38c0ef03800ecc08f02fc0b00e
noncomputable def c881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c881tll c881tlr
noncomputable def c881trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccfc3300cf03330cc333
noncomputable def c881trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cff03f33cfcf300fcc3f
noncomputable def c881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c881trl c881trr
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c881t⟩
theorem c881tll_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tll.values = true := by
  decide +kernel
theorem c881tlr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tlr.values = true := by
  decide +kernel
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c881tll c881tlr (by decide +kernel) c881tll_closed c881tlr_closed
theorem c881trl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881trl.values = true := by
  decide +kernel
theorem c881trr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881trr.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c881trl c881trr (by decide +kernel) c881trl_closed c881trr_closed
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 16276643237
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc10c080c1f007f01330400c303033000c3030ccc3c0c
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f3ccff33f3cc03330ccf0ef03830efc3bc33
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 16276643257
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300bcc1000bf01cc04f010307c01c004c01f0300300030c0c0004301
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcc3ff0ffcf33ccff3300fcc33fc38033f0383020038c0e3c3bc33
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 16276643277
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302f304002c00bc01fc04c0c00c000cf0300c1
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf33fccfcf300ccc33f038f0efc3bc33
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 16276643297
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00efc00400c100c08f00c000c0300ccc033f00c
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f030cc33333c3ccf033300cfc033cc0cff033
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 2) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 16276643337
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380c1f304302f033c0100c000c3033f01
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f30cfc333c3bf0e00ccf33
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 16276643377
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30200380c1f304002f033c0100c000c3033f01
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf33fccfcf300ccc33f038f0efc3bc33
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 16276643397
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe303bcc1fc040c10c08c01f004c0c00c000cf030f01
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3ff3cc03f30ffc333ccc0333c3bf0e30cff33
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 16276643457
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0800efc040c1f304c01f004c3c00c003cf0f0f01
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf33fccfcf300ccc33f038f0efc3bc33
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 16276643477
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f020c08f0230080c1f307c023c04c01f004c3c00c003cf0f3f01
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fff3f00fff33f3ccc3ff0cc03330ccf0e303bc0efc38f33
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 16276643497
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380c1f304302f0f3c0100c003c30f3f01
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f30cfc333c3bf0e00ccf33
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 16276643577
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0e0c080c20307c01fc07cc13cf3c3c0cf003c00c033030f3f3c
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff3cfc3ffccc3333ccccf330cfcce00cc0ce3c3bf0e333bc33
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 16279851217
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0340020034cc1f304c0dfc04001f00433000c3030ccc00c1
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfff33f0ccf33f3cff0e00cc30e303bc0e3c38c33
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 16283043217
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0383020038c0e0307cc100c3c01fc04002
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccfcf3f0ffc33fc3803330ccf33
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 16286243217
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03bcc10c0800e3c07f0100c0c01f0040c1
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcffcf300fcc3ff0ccf33fc3803330cff33
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 16292667217
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c30200c0b03023c33700cdf0337f0cdc0307f001003073030000c03030fc0c000cd
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f3c3cff0f3ccccffc330cccff333f30cc0c33c30ccf03ec00fbc03efc0f8fc33
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 16292747217
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc0fc0c333c0fbf03e0ccccf0fdfc3f7f001000c3f030003040302
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 16295843217
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0c08c3ef0f80c100c3c01fc07cc1
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 16299043217
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8302fc0bcc20307cc100c3c01fc07c02
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcf330ffc3ff0ccf33fcf803330cff33
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 16302243217
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0c08c3ef0f80c100c3c01fc07cc1
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 16308643237
noncomputable def c901tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x71a45144c4560025970000011a8400071a00044c4560000964045285c540002594514a17150001c6804513115825971a4514514520965c6800114514825971a0114514520000001131685c240000000000000c00965c6800000111025971a0000114520000964000485c54
noncomputable def c901tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x25f45144c58e4025970000044c6900025f00044c58e496552c04514523125954b45145148c400097c04513163925954b00001148c496552c0000004010000000000031004000070044c59a8400965c0114526a10025971145149a8400001c4513166a1096552c001145231
noncomputable def c901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 10580600412215940) c901tll c901tlr
noncomputable def c901trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x25945144c39c8000024044c5a17e00000044c44c39c802595514514a12e00025900044c39c8000964045130e7200965500045284b800000000031060200965500000484b8025970045144c6900001c45131131a4025970001144c6900965c45145131a402595404514a12e
noncomputable def c901trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x24044c39f6700000945130e7d9c025954045130b4700000944c44c64ec025954001130b4700965545144c2d1c00002400031191b00025901131154cc025954000000b0f000000003106240c000000c44c38903000259000003544c000965144c45533
noncomputable def c901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2548069409150) c901trl c901trr
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 7697735109737) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 4 6 0x45131601131645145201145200045245145101145100045145131101131100001145144c01144c44c44c00044c0000c4000004000003000000), (unpackWindows 6 4 6 0x965c00001c000259009655000009000000), c901t⟩
theorem c901tll_closed : every (GhostNGram.checkLocal c901M c901S 3) c901tll.values = true := by
  decide +kernel
theorem c901tlr_closed : every (GhostNGram.checkLocal c901M c901S 3) c901tlr.values = true := by
  decide +kernel
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 3) c901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 10580600412215940) c901tll c901tlr (by decide +kernel) c901tll_closed c901tlr_closed
theorem c901trl_closed : every (GhostNGram.checkLocal c901M c901S 3) c901trl.values = true := by
  decide +kernel
theorem c901trr_closed : every (GhostNGram.checkLocal c901M c901S 3) c901trr.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 3) c901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2548069409150) c901trl c901trr (by decide +kernel) c901trl_closed c901trr_closed
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 3) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 7697735109737) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 16308643337
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc040c1f3300cc3333c013c33c0c0c3000c00c03303033f0c
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfff33f0ccf33f3cff3e00cfc3e0c08c3e3cf8c33
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 16308643377
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4ce200136b80049376cce9bebb66d964000006430200016cd8c0a71580002010000000c804099ed9bb3c000000006000006ed9b240266026ed126fa809b659
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13379376ae74cdecddab9c004806499b00136cda66c099eed97db00019b1920d338800058f4cde4db3759337b36cdd60000321920c0998003893
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1261923534) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdb36026f76cb37626ed6cd99b6136c00c800100018000), (unpackWindows 5 3 5 0x1334ce299bc0048000), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 2) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1261923534) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 16308643477
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80c1f304302f3f3c0100c00fc33f3f01
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f30cfc333cfbf3e00ccf33
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 16308643497
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f80c1f304302f3f3c0100c00fc33f3f01
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcf330ffc3ff0ccf33fcf803330cff33
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 16318251217
noncomputable def c906tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1bb35ad6c84eecd6b5b213bb000d6c806ec06b5b213bb01ad6c806ec06b5ae01bb35ad6b800000000602bbb000069006ec0035ae01bb000d6c8
noncomputable def c906tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x135d8004b75003606badd409d81ad9590036d6b656409db5ad9590272d6b5d2535d800d9590000000c80409c800d749027206b5d2400d81ad959
noncomputable def c906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2960708862465) c906tll c906tlr
noncomputable def c906trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x35b2eee0012d6cbbb800481aeee60012d6bbb9809a81b2eee0276d6cadd40000064302003606cadd409d81b2b750036d6cadd53588004eae
noncomputable def c906trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12d6cb3dc09a809ddc70012d97775c00481b2cf700120192a6c00035ddda70000d97520d358800058f026a000e24c000365dda7
noncomputable def c906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13132931) c906trl c906trr
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3680168821) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd6c80d935ae035cd6b40d6800d00c800100018000), (unpackWindows 7 3 5 0x9aec09d801b026a9ac40048000), c906t⟩
theorem c906tll_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tll.values = true := by
  decide +kernel
theorem c906tlr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tlr.values = true := by
  decide +kernel
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2960708862465) c906tll c906tlr (by decide +kernel) c906tll_closed c906tlr_closed
theorem c906trl_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trl.values = true := by
  decide +kernel
theorem c906trr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trr.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13132931) c906trl c906trr (by decide +kernel) c906trl_closed c906trr_closed
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 2) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3680168821) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 17537443217
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cffcf33ccff3330fcc33f3080330c080300307c02fc0bc33
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 21377443237
noncomputable def c908tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f8e0e318b0be3918c62c137c462ce2cbe38000e2c2f8e00718b04df000038b137c006ce2c00000000602f8e00001800000c76f09137c0e2ce2c
noncomputable def c908tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4df001c59c400c458ee6c0000000c80537c0003671026e362f13009bc58bc4c063838b2ae018e462cab8026e002f13000c0d8ee6c
noncomputable def c908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106837756600) c908tll c908tlr
noncomputable def c908trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1563920c09bc62c7620000cab1d880000c8648300000190c0809b806c7624df118c59c400c0d95671003116559c409b8e2c762
noncomputable def c908trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13163b77d3798e2c5d74de718b175c0048d8eddf026f16566cc004b2acbbb026e000e64c0048064b9b026e36566cd379806c5d7
noncomputable def c908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338284967311) c908trl c908trr
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338970936945) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x22ca8d958c6238c4038c58e1b1ccab23160e2c00d801900018000), (unpackWindows 5 3 5 0x26f8003004dc0048000), c908t⟩
theorem c908tll_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tll.values = true := by
  decide +kernel
theorem c908tlr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tlr.values = true := by
  decide +kernel
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106837756600) c908tll c908tlr (by decide +kernel) c908tll_closed c908tlr_closed
theorem c908trl_closed : every (GhostNGram.checkLocal c908M c908S 2) c908trl.values = true := by
  decide +kernel
theorem c908trr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908trr.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338284967311) c908trl c908trr (by decide +kernel) c908trl_closed c908trr_closed
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 2) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338970936945) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 21377451257
noncomputable def c909tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f8e00037c8be3801bdf2009b800bc44026e392f11009bbe4bc44063801caac018e0df2ab000000000602f8e00001800001266f09018e3df2ab0
noncomputable def c909tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4df001be5c400c0e4ce6d0030f9339b537c00039714df001cb8b537c0df2e2dbe38f7bdf2000000032014df000038b537c3df2e2d
noncomputable def c909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3267947853768) c909tll c909tlr
noncomputable def c909trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1593120c09bbdf266200012ac99880000c8648300000190c0809b80726624df0f7be5c400c0e559710030f9565c409b8df2662
noncomputable def c909trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12f93377d3788df25d74de2f7c975c0048e4cddf026e395632c09bbe558cb026e000e24c0048064b9b00132acaecd37880725d7
noncomputable def c909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338016531855) c909trl c909trr
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338970667377) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1f2a8e559564f7c86f900727bde37bc037be4c1c9801900018000), (unpackWindows 5 3 5 0x26f8003004dc0048000), c909t⟩
theorem c909tll_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tll.values = true := by
  decide +kernel
theorem c909tlr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tlr.values = true := by
  decide +kernel
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3267947853768) c909tll c909tlr (by decide +kernel) c909tll_closed c909tlr_closed
theorem c909trl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909trl.values = true := by
  decide +kernel
theorem c909trr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909trr.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338016531855) c909trl c909trr (by decide +kernel) c909trl_closed c909trr_closed
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 2) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338970667377) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 21377459257
noncomputable def c910t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff03f030ccf033fc0cc3333f000800c1f0037f0cc000c0f0ccc00040302
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c910t⟩
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 2) c910t.values = true := by
  decide +kernel
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 21377467257
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f0ccccf0f3fc0cf30333c0cc0c3300c0bc00dc000bf0cc000c0f0cc00307c033
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 2) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 21377475257
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ccf033c0c0bc302c00cf00c1f0037f0cc000c0f0cc003040302
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f3fc0ff3333fccccf0f33f0cffc33030cf0c33f30cc3333
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 2) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 21377491257
noncomputable def c913tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c03300f00c30f0c0cc0f3000c0c30f0c3f30
noncomputable def c913tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc373c1003700d03070c1f330fccff303c1
noncomputable def c913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c913tll c913tlr
noncomputable def c913trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccf02fc08033f3373cd03370cd3334302
noncomputable def c913trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcffffcc03f3ccff33f3ccc3f
noncomputable def c913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c913trl c913trr
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c913t⟩
theorem c913tll_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tll.values = true := by
  decide +kernel
theorem c913tlr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tlr.values = true := by
  decide +kernel
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c913tll c913tlr (by decide +kernel) c913tll_closed c913tlr_closed
theorem c913trl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913trl.values = true := by
  decide +kernel
theorem c913trr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913trr.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c913trl c913trr (by decide +kernel) c913trl_closed c913trr_closed
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 21377507257
noncomputable def c914tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304fccff30ccc00c00f00333ccc
noncomputable def c914tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300b3cd000b30d003700d0c370cd
noncomputable def c914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c914tll c914tlr
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcc3fffcc03ff0fff33f0ccf3300cc3023c0bf0230cfcf3
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c914t⟩
theorem c914tll_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tll.values = true := by
  decide +kernel
theorem c914tlr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tlr.values = true := by
  decide +kernel
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c914tll c914tlr (by decide +kernel) c914tll_closed c914tlr_closed
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 21377531257
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fd0cff403c13000400c1f00f7300c3c33000f0000c330303c3c0f3cc
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03ffc3fc003f3c3ccf3f3f00fc0c330cccc03020c00b300203c083f33
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 5 3 2 0xfcc3f00), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 2) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 21377571257
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f703dccf40c13f33fcc0f07cccffc0ccc0fc003033c3cf03fc03cc
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffff3fccfcf3f0ffc3300ccc33fff43fdcff4ffd0c08f33
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 21377587257
noncomputable def c917tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13f33fcc0304ccc00c00f00333ccc
noncomputable def c917tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3308302030b0fdc0f433dccf73fd
noncomputable def c917tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c917tll c917tlr
noncomputable def c917trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cccf33fcccc333f0bfc200cfc33
noncomputable def c917trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33f3fcfff3f0fcf3f
noncomputable def c917tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c917trl c917trr
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c917t⟩
theorem c917tll_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tll.values = true := by
  decide +kernel
theorem c917tlr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tlr.values = true := by
  decide +kernel
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c917tll c917tlr (by decide +kernel) c917tll_closed c917tlr_closed
theorem c917trl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917trl.values = true := by
  decide +kernel
theorem c917trr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917trr.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c917trl c917trr (by decide +kernel) c917trl_closed c917trr_closed
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 21380643277
noncomputable def c918tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b8e00037d8ae3801bdf6009a800bc44026a3b2f11009abecbc44063801da6c018e0df69b000000000602b8e00001800001666f09018e3df69b0
noncomputable def c918tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d7000038b800c0ed3b710030fb4edc400000643024d7001bedc535c0defb71ae38f7bdf6000000032014d70000edc535c3defb71
noncomputable def c918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2993069946840) c918tll c918tlr
noncomputable def c918trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13b3120c00c0ecce6e0030fb339b80000c86483026a37d998809abdf66624d7037db8b935c3df6e2e026a01d99880005a76662
noncomputable def c918trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x26afb4e36c0048eccdd70012fb3375c09a8ed38db4d6201d973d3588df65cf026a000e24c0048064a9b001369daacd358bdf65cf
noncomputable def c918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329426597263) c918trl c918trr
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1330366606894) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d3b3df61bec01d9f698ed37bde37bc037becc1d9801900018000), (unpackWindows 5 3 5 0x26b8003004d40048000), c918t⟩
theorem c918tll_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tll.values = true := by
  decide +kernel
theorem c918tlr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tlr.values = true := by
  decide +kernel
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2993069946840) c918tll c918tlr (by decide +kernel) c918tll_closed c918tlr_closed
theorem c918trl_closed : every (GhostNGram.checkLocal c918M c918S 2) c918trl.values = true := by
  decide +kernel
theorem c918trr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918trr.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329426597263) c918trl c918trr (by decide +kernel) c918trl_closed c918trr_closed
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 2) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1330366606894) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 21383843277
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff03f030ccf033fc0cc333300c0800c1f000bf0cc000c0f0ccc0007c00e
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 2) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 21390243277
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ccf033f0c0bc00ec00cf00c100c0bf0cc000c0f0cc003070302
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f3fc0ff3333fccccf0f33f0cffc33030cf0c33f30cc3333
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 21403043277
noncomputable def c921tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304fccff30ccc00c00f00333ccc
noncomputable def c921tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03bf0200383020008c02f008f02
noncomputable def c921tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c921tll c921tlr
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcc3fffcc03ff0fff33f0ccf3300cf30ec33b3ce30cfcf3
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c921t⟩
theorem c921tll_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tll.values = true := by
  decide +kernel
theorem c921tlr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tlr.values = true := by
  decide +kernel
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c921tll c921tlr (by decide +kernel) c921tll_closed c921tlr_closed
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 21415843277
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fc0c330ccccf0f3003040302000c0f0cccc007c03e
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 2) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 21435043277
noncomputable def c923tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13f33fcc0304ccc00c00f00333ccc
noncomputable def c923tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf803ec0f8fc20308cc2f30bfc2
noncomputable def c923tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c923tll c923tlr
noncomputable def c923trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cccf33fcccc33c3fb3fe00cfc33
noncomputable def c923trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33f3fcfff3f0fcf3f
noncomputable def c923tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c923trl c923trr
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c923t⟩
theorem c923tll_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tll.values = true := by
  decide +kernel
theorem c923tlr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tlr.values = true := by
  decide +kernel
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c923tll c923tlr (by decide +kernel) c923tll_closed c923tlr_closed
theorem c923trl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trl.values = true := by
  decide +kernel
theorem c923trr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trr.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c923trl c923trr (by decide +kernel) c923trl_closed c923trr_closed
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 21377459297
noncomputable def c924tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cdf033400c1c0307000d3c333f0cc000c0f0f0fc3c00001
noncomputable def c924tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf030230c0bc3020000b0002ccf34f3cdfcf340302
noncomputable def c924tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c924tll c924tlr
noncomputable def c924trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc330f0cc0c33c30cccc33cc0ccf033300cfc0330c0cff033
noncomputable def c924trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fcf0f3fc3cfc03fcccccf3333f0cffc330cccff333
noncomputable def c924tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c924trl c924trr
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c924t⟩
theorem c924tll_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tll.values = true := by
  decide +kernel
theorem c924tlr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tlr.values = true := by
  decide +kernel
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c924tll c924tlr (by decide +kernel) c924tll_closed c924tlr_closed
theorem c924trl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924trl.values = true := by
  decide +kernel
theorem c924trr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924trr.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c924trl c924trr (by decide +kernel) c924trl_closed c924trr_closed
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 21377475297
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc08fcdff343c1ff300c10f37cccffc0ccc0fc003033c3cf03fc0fcc
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ffcfff0fffcfc0fff3ffc3fffcf03ffcccc33f0ccf33f3cf33f
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 21377491297
noncomputable def c926tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf300f0c3c33003cc3cfc00ff0000c0f0f000fc0fff0
noncomputable def c926tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333300c080f02030cc33cd3ff3000c103f043fcd
noncomputable def c926tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c926tll c926tlr
noncomputable def c926trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fff00fff03f003fc0ff33c3cc03f33cfccfff3
noncomputable def c926trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff03fffcfff0fffc33fffc3fc03fff0ffff3ff
noncomputable def c926tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c926trl c926trr
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c926t⟩
theorem c926tll_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tll.values = true := by
  decide +kernel
theorem c926tlr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tlr.values = true := by
  decide +kernel
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c926tll c926tlr (by decide +kernel) c926tll_closed c926tlr_closed
theorem c926trl_closed : every (GhostNGram.checkLocal c926M c926S 2) c926trl.values = true := by
  decide +kernel
theorem c926trr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926trr.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c926trl c926trr (by decide +kernel) c926trl_closed c926trr_closed
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 2) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 21377499297
noncomputable def c927tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30ff000c0cf0f3c3ff0
noncomputable def c927tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0c34f0dfc34c0d0c040c10037c0d
noncomputable def c927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c927tll c927tlr
noncomputable def c927trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0ccf33fccc033ff340020c08c33
noncomputable def c927trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcffff3fc0ffc3fccff0ff
noncomputable def c927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c927trl c927trr
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c927t⟩
theorem c927tll_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tll.values = true := by
  decide +kernel
theorem c927tlr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tlr.values = true := by
  decide +kernel
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c927tll c927tlr (by decide +kernel) c927tll_closed c927tlr_closed
theorem c927trl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927trl.values = true := by
  decide +kernel
theorem c927trr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927trr.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c927trl c927trr (by decide +kernel) c927trl_closed c927trr_closed
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 21377515297
noncomputable def c928tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccffc00cc3333cf000c00f033c0ff0
noncomputable def c928tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33ff3430200cc3cdff300c10f04fcd
noncomputable def c928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c928tll c928tlr
noncomputable def c928trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcfff300fccf30cccf33fccfcf3
noncomputable def c928trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcffff3f0cff33f3cff0ff
noncomputable def c928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c928trl c928trr
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c928t⟩
theorem c928tll_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tll.values = true := by
  decide +kernel
theorem c928tlr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tlr.values = true := by
  decide +kernel
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c928tll c928tlr (by decide +kernel) c928tll_closed c928tlr_closed
theorem c928trl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928trl.values = true := by
  decide +kernel
theorem c928trr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928trr.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c928trl c928trr (by decide +kernel) c928trl_closed c928trr_closed
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 21377531297
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc083fd3ff7ffd3333ccc00c0cf0f3c00c1
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fc0ffc3fccfff3330cfc333ccfcf3
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 21377555297
noncomputable def c930tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffc0cccf3303f000c0cf0f3c0ff0
noncomputable def c930tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfffd0c083fdff300c10f04ffd
noncomputable def c930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c930tll c930tlr
noncomputable def c930trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03ff0ffcf3f0ccf33fccfff3
noncomputable def c930trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16191) c930trl c930trr
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c930t⟩
theorem c930tll_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tll.values = true := by
  decide +kernel
theorem c930tlr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tlr.values = true := by
  decide +kernel
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c930tll c930tlr (by decide +kernel) c930tll_closed c930tlr_closed
theorem c930trl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930trl.values = true := by
  decide +kernel
theorem c930trr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930trr.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16191) c930trl c930trr (by decide +kernel) c930trl_closed c930trr_closed
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part134

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def c931M : Machine 4 := unpackMachine4 21377571297
noncomputable def c931tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333ff033303f000c0cf0f3c0ff0
noncomputable def c931tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08ffdfff43c13f33fcc03043fd
noncomputable def c931tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c931tll c931tlr
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ffcfff0fffcfc0fff3ffc3fffcf03ffcccc33f0ccf33f3cf33f
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c931t⟩
theorem c931tll_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tll.values = true := by
  decide +kernel
theorem c931tlr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tlr.values = true := by
  decide +kernel
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c931tll c931tlr (by decide +kernel) c931tll_closed c931tlr_closed
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 21377579297
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3023ff7ffd0f07fcc03043fdf333ff03333cf000c0cf03fc0fcc
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffffffc3ff33ffcffcffc0ffcf3ffccf3330cfc33fccfc3f
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 21377595297
noncomputable def c933tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffc0cccf3303f000c0cf0f3c0ff0
noncomputable def c933tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfffd0c083fdff300c10f04ffd
noncomputable def c933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c933tll c933tlr
noncomputable def c933trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fffcf03ff0ffcf3f0ccf33fccc3f3
noncomputable def c933trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16191) c933trl c933trr
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c933t⟩
theorem c933tll_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tll.values = true := by
  decide +kernel
theorem c933tlr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tlr.values = true := by
  decide +kernel
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c933tll c933tlr (by decide +kernel) c933tll_closed c933tlr_closed
theorem c933trl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933trl.values = true := by
  decide +kernel
theorem c933trr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933trr.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16191) c933trl c933trr (by decide +kernel) c933trl_closed c933trr_closed
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 21377443337
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3c33f0c3333c0c00c000c303030c
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccfcf3f0ffc330c0803330ccf33
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 21377459357
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x8f0dfc373c1c3043c10c343013f33fcc333003003c00ccf3300c1
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff30ffff300ffc3ffccfc333ccc0333c0bf0230cfcf3
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 21377467357
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30bf0d0c080c2030430d00c0cccf330f0d
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f33cfcf3f0fcf3330cfc330ccff33
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 21377491357
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03430d030400d3034cccf330c0c00c000cf030001
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf33fccfcf300ccc33fc340020c0bc33
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 21377499357
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34c0df03430d00040c100c0cccf33000d
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f30cfc33000830200ccf33
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 21377515357
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc340020c340c10f04f0dff33ccc3f300cc00c00f03330301
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f00fcc3ffcfff33f3cfc3300ccc333ccfff3
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 21377531357
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff433d3cf7f3d3333ccc00c0cf0f3c00c1
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f30cfc33fff430200ccf33
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 21377547357
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33080020c08f3d0f0433dfcf43013f33fcc333003003c00ccf3300c1
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cffff3f0fcf3ffccfc333ccc0333f0bfc230cfcf3
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 21377555357
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08f3dfcf40c100c0cccf33033d
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fff3330cfc333ccccf3
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 21377571357
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf43c10c040c10cf7ccc3f300cc00c00f03333fcc
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffffffcfc3ffcfcf33fcccc330c08033f0cfcf3
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 21377579357
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd03f4f3dfcf4cfd0f07fcc0307ccc00c0ccc3f3033d
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc033fff430230cff33
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 21377595357
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0bf3d000833d03043c13cf7fcc0f30fcc33300300fc00ccf330301
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff33ffcfffcffc3f3cfc0ffffcc0f3f3ccf3330cfc33fcccc3f
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 21380643377
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff043020f07fcc0304fc1f3333f033330f000c00f00fc0fcc
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc0333c3bf0e30cff33
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 21383843377
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30e3c0bf02cf070c10f04302ff33ccc3f300cc00c00f033300c1
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fc03f30fff3ff3ccf33fcccc33fc38033f0cfff3
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 21387043377
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3b0c20c38f0e030430200c0cccf3300c2
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f33cfcf3f0fcf3330cfc330ccff33
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 21390243377
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc383f0e03c0803020cc083f0200304c3cc3cf30c0cc000c000f03c33003c1
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fffc3ff3c3ffc0fc0c3fff0fcc3f33cfccc0f30cccc3f333c3cf303f
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0x3c3300), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 2) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 21396643377
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe30380c10008302f030ccc00c000c3033ccc
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf33fccfcf300ccc330c38f0efc3bc33
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 21403043377
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3800e303bc0e030400200c0cccf330302
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccfcf3f0ffc33fc3803330ccf33
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 21406243377
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0efc3830203043c10c3bccc3f300cc00c00f03333fcc
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff30ffc3ffcffcf3ffccf3330cfc33fccc03f
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 21415843377
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ef3043020cf80c100c0cccf330cc1
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 21419043377
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33e3f0bfc233083c10c0bcc2ff33ccc3f300cc00c00f033300c1
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3ff3ccf33fcccc33fcf8033f0cfff3
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 21422243377
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf80c100c0cccf330302
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fff3330cfc333ccccf3
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 21428643377
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf8f3e03043c10c0bccc3f300cc00c00f03333fcc
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f3ccff3300ccc33f0cfcf3
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 21435043377
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff8cfef3fbf3e0cf8f3e03f80c203043023f300303333cccff303c2
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcfcf33fcfc3ffccc3333cccc33fff8033f0cccf3
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 21438243377
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333cfbf3e0c080c10f0433e3f33ccc0f300cc00c03f03333fcc
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff03fcf3ffcfccff30ffcf3ffcff33f0ccf3303cfc3f
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 21377443397
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc30203043c100cfccc3f300cc00c00f03333fcc
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0cfcf3ffcfcff3ffcccf33ccff33f3cfc3f
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 21377459437
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cdc000400c1f0034f0fc000c3f030fc0f3f0fc
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fc33333c3cff033f000803023c0cc0c33
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 21377475437
noncomputable def c961tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c0fc0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c961tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0f04ccdf337ffc33f3cfc3ff00c1
noncomputable def c961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c961tll c961tlr
noncomputable def c961trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc33ff3430200cfc33
noncomputable def c961trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ffcffc0fff0ff33ffcff0ff
noncomputable def c961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c961trl c961trr
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c961t⟩
theorem c961tll_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tll.values = true := by
  decide +kernel
theorem c961tlr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tlr.values = true := by
  decide +kernel
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c961tll c961tlr (by decide +kernel) c961tll_closed c961tlr_closed
theorem c961trl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961trl.values = true := by
  decide +kernel
theorem c961trr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961trr.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c961trl c961trr (by decide +kernel) c961trl_closed c961trr_closed
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 21377491437
noncomputable def c962tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c962tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff0cfc0cf0f3cfcf3cfc
noncomputable def c962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c962tll c962tlr
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffff3fccfcf3f0ffc3300ccc33ff37ccd0f34fcd0c08f33
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c962t⟩
theorem c962tll_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tll.values = true := by
  decide +kernel
theorem c962tlr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tlr.values = true := by
  decide +kernel
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c962tll c962tlr (by decide +kernel) c962tll_closed c962tlr_closed
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 21377499437
noncomputable def c963tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f3f3c33f3cf000c3c30fcc3ff0
noncomputable def c963tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c37c0d0c3400dfff00010304c0d
noncomputable def c963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c963tll c963tlr
noncomputable def c963trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc30200cffcd3337ccd3f34002
noncomputable def c963trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff33ccff33f3cfc3f
noncomputable def c963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c963trl c963trr
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c963t⟩
theorem c963tll_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tll.values = true := by
  decide +kernel
theorem c963tlr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tlr.values = true := by
  decide +kernel
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c963tll c963tlr (by decide +kernel) c963tll_closed c963tlr_closed
theorem c963trl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963trl.values = true := by
  decide +kernel
theorem c963trr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963trr.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c963trl c963trr (by decide +kernel) c963trl_closed c963trr_closed
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 21377515437
noncomputable def c964tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c964tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07ffc0307cfcfcf00fc33f0ffc
noncomputable def c964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c964tll c964tlr
noncomputable def c964trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc33f0cc302f334fcdff34033
noncomputable def c964trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33ff3cfff3f0fcf3f
noncomputable def c964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c964trl c964trr
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c964t⟩
theorem c964tll_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tll.values = true := by
  decide +kernel
theorem c964tlr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tlr.values = true := by
  decide +kernel
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c964tll c964tlr (by decide +kernel) c964tll_closed c964tlr_closed
theorem c964trl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964trl.values = true := by
  decide +kernel
theorem c964trr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964trr.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c964trl c964trr (by decide +kernel) c964trl_closed c964trr_closed
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 21377571437
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x304cfd3ff3cfc0ff3ffcfcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cc3023ff7ffd00cff33
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 21377579437
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfd0f04cfdfff3cfc3ff00c1fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cc3023ff7ffd00cff33
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 21377595437
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40c10f04ffcf3f03fcfff3f3cffc3c3cf3c0030f0c3f300fc0cfc
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffff3fffcfc3ff3fff33f0ccf3300ccffdfff430230cfcf3
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 21377459457
noncomputable def c968tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30001fc3f0f3fcfcff030fc000c000f0003f0f0fc
noncomputable def c968tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc334f00dfc037c00df000400c100f04300d
noncomputable def c968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49153) c968tll c968tlr
noncomputable def c968trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ccf033fc0cc03020c008f002fc0080f02
noncomputable def c968trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fcf03ffc0fc003f0fcccf0f33cfcc303f
noncomputable def c968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c968trl c968trr
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 5 3 2 0x3f3c3f00), c968t⟩
theorem c968tll_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tll.values = true := by
  decide +kernel
theorem c968tlr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tlr.values = true := by
  decide +kernel
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49153) c968tll c968tlr (by decide +kernel) c968tll_closed c968tlr_closed
theorem c968trl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trl.values = true := by
  decide +kernel
theorem c968trr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trr.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c968trl c968trr (by decide +kernel) c968trl_closed c968trr_closed
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 21377467457
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302fc370020c080c100c0cfcf3f3c0d
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 21377475457
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff03f030ccf033fc0cc3333f00cff00d00c0bf0fc000c0f0fc003073033
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 21377499457
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d0034c0df03400100c0cfcf3f00c1
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccfcf3f0ffc330c0803330ccf33
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 21377515457
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdfc37ccdf0343c13034f0dfff3cfc3ff00fc00c00f033f00c1
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cfcc3ff0fff3fffcff33f3cfc3300ccc333ccc03f
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 21377547457
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c0bc3d3cf7f3df3f00c100c00fc33f0c3d
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcf330ffc3ff0ccf33f30803330cff33
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 21377579457
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfdf0f7f3df3f7ffc0307cfc00c0cfc3ff03c1
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffffffcfc3ffcfcf33fcccc330c08033f0cfcf3
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 21377595457
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdf3f4ffdfcf43c1f0f4cfdfff03fc3ff0cfc00c03f0f3f00c1
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3ffffcff33f3cfc3300ccc333ccfc3f
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 21390243477
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff03f030ccf033fc0cc3333f00cc0302fc03bf0fc000c0f0fc003073033
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 2) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 21396643477
noncomputable def c977tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3f3c03f0cfc30f3c3c00c00f000f0f3c
noncomputable def c977tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc20c08f02fc08c02fff00c10f07c02
noncomputable def c977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c977tll c977tlr
noncomputable def c977trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc03330cfc33fc3bcce303bc0e3c3bfce
noncomputable def c977trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3ff3cfff300ffc3f
noncomputable def c977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c977trl c977trr
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c977t⟩
theorem c977tll_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tll.values = true := by
  decide +kernel
theorem c977tlr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tlr.values = true := by
  decide +kernel
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c977tll c977tlr (by decide +kernel) c977tll_closed c977tlr_closed
theorem c977trl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977trl.values = true := by
  decide +kernel
theorem c977trr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977trr.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c977trl c977trr (by decide +kernel) c977trl_closed c977trr_closed
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 21403043477
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e0c0800e30380c100c0cfcf3f0002
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 21406243477
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cce3c3bf0e30383c10c0bc0efff3cfc3ff00fc00c00f033f00c1
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cfcc3ff0fff3fffcff33f3cfc3300ccc333ccc03f
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 21415843477
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcc10c08c3ef007f0100c0cfcf3f00c1
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccfcf3f0ffc33fcf803330ccf33
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 21419043477
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8302fc0bcc2f3f00c100c00fc33f3c02
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcf330ffc3ff0ccf33fcf803330cff33
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 21435043477
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8ffe33fbc3efcfbcfe0c0bffc0307cfc00c0cfc3ff03c2
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fcff3ffcff3f33ccf33fccfc3300ccc330ccfcf3
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 21438243477
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffe33fbcfef0f83c10c0bf3efff03fc3ff0cfc00c03f0f3f00c1
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3ffffcff33f3cfc3300ccc333ccfc3f
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 21377443537
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0bffc03043c1f3f03fc00c03f033f0ffc
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcfffccfcf330cfc333ccfff3
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 21377459557
noncomputable def c985tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf37000d30337c0cd0000400c1000c0f0fcfc3f300c1
noncomputable def c985tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00ccc302f0c080033c000803023cf37f3cd0000b0302
noncomputable def c985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c985tll c985tlr
noncomputable def c985trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cf0c33330cfcc333c0cff033f00cc3033cc0cc0c33
noncomputable def c985trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03ffccccf0f3fc3cf33333f0cffc330ccccf333
noncomputable def c985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c985trl c985trr
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c985t⟩
theorem c985tll_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tll.values = true := by
  decide +kernel
theorem c985tlr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tlr.values = true := by
  decide +kernel
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c985tll c985tlr (by decide +kernel) c985tll_closed c985tlr_closed
theorem c985trl_closed : every (GhostNGram.checkLocal c985M c985S 2) c985trl.values = true := by
  decide +kernel
theorem c985trr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985trr.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c985trl c985trr (by decide +kernel) c985trl_closed c985trr_closed
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 2) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 21377475557
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff343020f340c10f04fcd3ff0cfcf3f0ff000c03f0ffc3ffc
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfffffff3fc0ffc3fc3fff0ffcf3ffccf3330cfc33fccff3f
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 21377491557
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3343cd0337ffc0304ccdf3f3f3c33f033c00c03303cf0ffc
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc033ff3430230cff33
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 21377499557
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd3c37f0df03400d303430d0c07ffc0007cfc00c0cfc3ff00c1
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cc302ff3400200cff33
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 21377515557
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc080333f343c10f37fcdfff3cfc3ff00fc00c00f033f00c1
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f3fcccf3f3ccf33f0cc333fccfff3
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 21377531557
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffcf3f0fcf3330cfc33fccc3023ff7ffd030403033f3cfc0ff4033
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 21377555557
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff43020f043fd3ff4ffcfff3cfc00c0cfc0ff00c1
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffcf3ffccf3330cfc33fccfc3f
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 21377571557
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd03043c10ff43fc3ff0cfc00c03f0f3f3ffc
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f3ccff3300ccc33f0cfcf3
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 21377579557
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd0c083c10ff4ffd3ff3ffc00c0cfcf3f00c1
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcfffccfcf330cfc333ccfff3
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 21377595557
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc080333ff43c10ff7ffdfff03fc3ff0cfc00c03f0f3f00c1
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffc3f3ffcff33f0ccf33f3cfc3f
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 21380643577
noncomputable def c995tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff3cfc0ff30fc00c00f003f0cfc
noncomputable def c995tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38fc2ff08302fff00c10f043c2
noncomputable def c995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c995tll c995tlr
noncomputable def c995trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf33fccfc33ff3803330cc333
noncomputable def c995trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33f3fcfff3f0fcf3f
noncomputable def c995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c995trl c995trr
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c995t⟩
theorem c995tll_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tll.values = true := by
  decide +kernel
theorem c995tlr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tlr.values = true := by
  decide +kernel
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c995tll c995tlr (by decide +kernel) c995tll_closed c995tlr_closed
theorem c995trl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995trl.values = true := by
  decide +kernel
theorem c995trr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995trr.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c995trl c995trr (by decide +kernel) c995trl_closed c995trr_closed
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 21387043577
noncomputable def c996tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc302000080302c0c0800c1000c0f0fcfc3f300c1
noncomputable def c996tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3cefcf3833cec0038c0cef033b33ce
noncomputable def c996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246530) c996tll c996tlr
noncomputable def c996trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c33330cfcc330f0cc0c330c0ccf033fc0cf0c33
noncomputable def c996trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fcf0f3fc3ccf333ff0cc3333ccccff333
noncomputable def c996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c996trl c996trr
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c996t⟩
theorem c996tll_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tll.values = true := by
  decide +kernel
theorem c996tlr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tlr.values = true := by
  decide +kernel
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246530) c996tll c996tlr (by decide +kernel) c996tll_closed c996tlr_closed
theorem c996trl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trl.values = true := by
  decide +kernel
theorem c996trr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trr.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c996trl c996trr (by decide +kernel) c996trl_closed c996trr_closed
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 2) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 21396643577
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf38ccef3380c203043020338ffc33f3cfc3cf00300cc033cfcf3ffc
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcfcf33fcfc3ffccc3333cccc33ff38033f0cccf3
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 21403043577
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3bf0ef03800e303830e000bffc0307cfc00c0cfc3ff0302
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc0333f3bfce30cff33
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 21406243577
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333f3bfce0f083c10c083cefff3cfc3ff00fc00c00f033f00c1
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f3fcccf3f3ccf33f0cc333fccfff3
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 21412643577
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffcf3f0fcf3330cfc33fccfffe0ff8ffe030403033f3cfc0c08033
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 21419043577
noncomputable def c1001tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302fff00c1f00bcfc00c00fc33f0ffc
noncomputable def c1001tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3fbc3ef3083c2ff0bf3e
noncomputable def c1001tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1001tll c1001tlr
noncomputable def c1001trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf33fccfc33fff803330cc333
noncomputable def c1001trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3fcfff330fcf3f
noncomputable def c1001tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1001trl c1001trr
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1001t⟩
theorem c1001tll_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tll.values = true := by
  decide +kernel
theorem c1001tlr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tlr.values = true := by
  decide +kernel
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1001tll c1001tlr (by decide +kernel) c1001tll_closed c1001tlr_closed
theorem c1001trl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001trl.values = true := by
  decide +kernel
theorem c1001trr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001trr.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1001trl c1001trr (by decide +kernel) c1001trl_closed c1001trr_closed
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 21422243577
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc333ff83c20ffbffe0304ffcfff3cfc00c0cfc0ff0302
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3ffcf33fcff330cccf3333cfff3
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 21428643577
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbffe0f083c10c083fefff03fc3ff0cfc00c03f0f3f00c1
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f3fcfff3fcfff3333cc33330cfc333ccfcf3
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 21435043577
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff80330f083fe3ffbffc0307cfc00c0cfc3ff0302
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffffffcfc3ffcfccf3f3ccf33f0cc333fcccff3
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 21438243577
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cfffe00cc3fe0c083c23ff80c13ff3ffcf3f00300fc0cfc0ff03c1
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3ffcffcff3fcfcf30fcff330cccf3333cfff3
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 21377443597
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc3303043c10c083fc3ff0cfc00c03f0f3f3ffc
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffff3f0ffcf33ccff330fcff3f
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 22657451237
noncomputable def c1007tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f8e3def7b0063801b2b22f8e00037b0be3801bdec2f8e0def7b04df001b38b137c0dece2c00000000602f8e00001804df000038b137c3dece2c
noncomputable def c1007tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4df001bd9c409b8d8bc45026ef62f11537c00036710000000c804000325bc250638f7b2b2000c0d92e6c0030f64b9b009b800bc45
noncomputable def c1007tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106851912392) c1007tll c1007tlr
noncomputable def c1007trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1564920c09bbdec9620000cab25880000c8648300000190c0809b806c9624df0f7bd9c400c0d956710030f6559c409b8dec962
noncomputable def c1007trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12f64b77d3788dec5d74de2f7b175c0048d92ddf026ef6562cc004b2acbcb026e000e24c0048064b9b026e36562cd378806c5d7
noncomputable def c1007tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338016531855) c1007trl c1007trr
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338970666609) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1eca8d957b243649ef78def00decab1ef60dec00d801900018000), (unpackWindows 5 3 5 0x26f8003004dc0048000), c1007t⟩
theorem c1007tll_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tll.values = true := by
  decide +kernel
theorem c1007tlr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tlr.values = true := by
  decide +kernel
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106851912392) c1007tll c1007tlr (by decide +kernel) c1007tll_closed c1007tlr_closed
theorem c1007trl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trl.values = true := by
  decide +kernel
theorem c1007trr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trr.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338016531855) c1007trl c1007trr (by decide +kernel) c1007trl_closed c1007trr_closed
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338970666609) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 22657451257
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff03f030ccf033fc0cc3333f0008f0cdfc3370001000c3c00c003040302
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 22657451277
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f0ccccf0f3fc0cf30333c0cc0c3300c0bf0cdc000800c1000c3c00c3c337c033
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 22657451297
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ccf033c0c0bc302c00ccf0cdfc33400c1000c3c00cc03040302
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f3fc0ff3333fccccf0f33f0cffc33030cf0c33f30cc3333
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 22657451337
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333730c03040cd003300c00c0c30f0c030c
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccfcf3f0ffc330c0803330ccf33
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 22657451377
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x230080cd3337ccd0c3330c00c000cc0300c1
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcffcf300fcc3ff0ccf330c0803330cff33
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 22657451537
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03043c10ff00fcc3f33fcc0f0ff0ffc3cf000c0cf00fc333c
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcff33f3cfc3ff0cc03330cffcd0f34fcd0c08f33
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 22657451577
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x308cc23337ccd0c0b33c030703c00c003c0cf00cd
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff3cfc3f0cfcf33fccfc3300ccc330ccccf3
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 22657459217
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff03f030ccf033fc0cc3333f0008f0cdfc33400c1000c30001f00340302
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 22660667217
noncomputable def c1016tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32010001686f096b8e006d6d8ae3836b5b62b8e35ad6d8063836da70018e35b69c000000000602b8e0000180063801da702b8e00036d8
noncomputable def c1016tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d7000038b800c0ed3b710030db4edc400000643024d7001b6dc535c0dadb71026a3b2f0f409ab6cbc3d4d70000edc535c35adb71
noncomputable def c1016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41473326141) c1016tll c1016tlr
noncomputable def c1016trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13b4120c00c0ed0e6e0030db439b80000c86483026a36da18809ab5b68624d7036db8b935c35b6e2e026a01da1880005a76862
noncomputable def c1016trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x26adb4df6c0048ed0dd70012db4375c09a8ed37db4d5e01d973d3578db65cf026a000de4c0048064a9b001369dab0d357b5b65cf
noncomputable def c1016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329158161807) c1016trl c1016trr
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1330366606894) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d3b35b61b6c01d9b698ed36da03b41ad68dad00da01900018000), (unpackWindows 5 3 5 0x26b8003004d40048000), c1016t⟩
theorem c1016tll_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tll.values = true := by
  decide +kernel
theorem c1016tlr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tlr.values = true := by
  decide +kernel
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41473326141) c1016tll c1016tlr (by decide +kernel) c1016tll_closed c1016tlr_closed
theorem c1016trl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trl.values = true := by
  decide +kernel
theorem c1016trr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trr.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329158161807) c1016trl c1016trr (by decide +kernel) c1016trl_closed c1016trr_closed
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1330366606894) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 22676667217
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03bccd0c0800e03040cd00c0c30f0c0ccd
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccfcf3f0ffc33cc3803330ccf33
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 22692667217
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30302f0c0bf0cdf0334f0cd00c0b00c1003373030000c030300030700cd
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f3fc0fff3330cccf33333c3cfcc333f0cc0c33c00fbc03ec30cffc33
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 22708667217
noncomputable def c1019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303eff343020f34ccdf334fcd0304ff0ffc3cf000c0cf00fc03c1
noncomputable def c1019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcff33f3cfc3ff0cc03330cc3fe03fb0fecff8f33
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1019t⟩
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tl.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tr.values = true := by
  decide +kernel
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 22657491257
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0c0b0c10334ccd3c33f0c00c03300c300c1
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcffcf300fcc3ff0ccf33fc0803330cff33
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 22657491277
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30bccd0c080c2fc300c100c030c3c30ccd
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f33cfcf3f0fcf3330cfc330ccff33
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 22657491297
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccd3f334c0cd3c3340ccd0cc3000c1000c003300ccc00cc1
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccff303ffc0ff333f3c3ccccf3030cc3333303ccfcf3
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 22657491337
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3c33f0c0307c0c00c000c303030c
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccfcf3f0ffc330c0803330ccf33
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 22657491357
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d00040c1003430c3c30c0c00c000cf033f0c
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf33fccfcf300ccc33f3340020c0bc33
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 22657491397
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc080cd3337ccd3c33f0c00c03300c300c1
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f00fcc3ff0fff3330cfc333ccfcf3
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 22657491437
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f340c13cf3f3c3334ff0ffc0cf000c0330f3c033c
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc033ff3430230cff33
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 22657491477
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30233080cd3337ccd3cf3f3c00c03300cf00c1
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f3ccff3300ccc33f0cfcf3
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 22657491497
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08ccdf337f3c00c033c3cf00c1
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fff3330cfc333ccccf3
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 22657491537
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03043c13ff3cfc0ff3ffc03f0f3cfcf03f000c00f00cf0cfc
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cc3023f37fcd00cff33
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 22657491557
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03040cd3334f3c00c03300cf3f3c
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 22657491597
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff343020f34ccdf334fcd0f07f3c030433c00c03303cf00cd
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff03fcf3ffcfccff30ffcf3ffcff33f0ccf3303cfc3f
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 22657499217
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333430d3c37f0d0034c0d00c00010307c0d
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f30cfc33000830200ccf33
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 22657515217
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330c0803330ccccd00c00c10337ccd
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcf33ccff3333cfc3f
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 22657531257
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd30080fd03070c133f7f0cc007c0c00c0c0c3c33301
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfc03ffccfcf330fcc33f0cff020c08f0200ccf33
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 22657531277
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302f3f70020c080c100c3c0cfc30cfd
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 22657531297
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff03f030ccf033fc0cc3333f00cff0fd00c0800c1000c3f00c3c3f73033
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 22657531337
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f7c0c00c000c3033f0c
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 22657531397
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc080fd33f7cfd3c33f0c00c0c0cf0300c1
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f00fcc3ff0fff3330cfc333ccfcf3
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 22657531477
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c080fd33f7cfd3cf3f3c00c0c3cf0f00c1
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcf330ffc3ff0ccf33f30803330cff33
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 22657531537
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40c13ff3ffc0f04cfcf3f3c3c00c03f0fcf03fc
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc033fff430230cff33
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 22657531597
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffdf3f43c133f43fdfff3cfc3ff3f3c00c3c3c33f00c1
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3ffffcff33f3cfc3300ccc333ccfc3f
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 22692747217
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc0fff03e030cc33333c3f7f0fd000c3f030003040302
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part134

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def c1043M : Machine 4 := unpackMachine4 22657571237
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30200c0b03023c3f400c1c0307f0fd3cf3033ccccf30c0cc000c3000cf0333f3cc
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f3c3cff0f33cccc3333ccccff3333f0cc3c33cf0cccc33030cf0c33f30cffc33
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246530) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246530) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 22657571257
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f43c103f4cfdff303cc3f30ff000c03f0ffc00c1
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cc3023ff7ffd00cff33
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 22657571337
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdff303cc3f300c13c33c0c0c3000c00c03303033f0c
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc033fff430230cff33
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 22657571357
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd3cf7f3d0f04301030433d3f33ccc0f300cc00c00f03333fcc
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcff33f3cfc3ff0cc03330cc0023ff7ffd0c08f33
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 22657571397
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc080333ff4cfdf3f7ffd0f07fcc03043cc00c03f03f300fd
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f3fcccf3f3ccf33f0cc333fccfff3
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 22657571437
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x304cfd3ff3cfc0ff3ffcfcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cc3023ff7ffd00cff33
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 22657571457
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffcf3f0fcf3330cfc33fccc30233f7cfdfff00300ff0ffc0304033
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 22657571497
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd0c083fd33f7cfd3ff7ffc03043fc00c03f03ff03c1
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffcf3ffccf3330cfc33fccfc3f
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 22657571537
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff43c133f7cfd3ff3ffc00c03f00ff00c1
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f3ccff3300ccc33f0cfcf3
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 22657571557
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff7ffc03043fc00c03f03ff03c1
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f3ccff3300ccc33f0cfcf3
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 22657571597
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc080333ff7cfd0ff7ffd0f07ffc03043fc00c03f03ff0cfd
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffc3f3ffcff33f0ccf33f3cfc3f
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 22657579217
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccffdfff430233f7cfd00c00c10f043fd
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf3f0ccf33fccfff3
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 22657595217
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33fff430200cfcfd0ff43c100c00c133f4ffd
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffffcfc3ffccfcf30fcff3f
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 23940643257
noncomputable def c1056tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x830103070c10c3330c00c000cc030001
noncomputable def c1056tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcec308cc2f30bf020c0b3023c080c2
noncomputable def c1056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1056tll c1056tlr
noncomputable def c1056trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c0ccc33333bcce00cfc33
noncomputable def c1056trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3ff3cc03fc0ffc3f
noncomputable def c1056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1056trl c1056trr
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1056t⟩
theorem c1056tll_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tll.values = true := by
  decide +kernel
theorem c1056tlr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tlr.values = true := by
  decide +kernel
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1056tll c1056tlr (by decide +kernel) c1056tll_closed c1056tlr_closed
theorem c1056trl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056trl.values = true := by
  decide +kernel
theorem c1056trr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056trr.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1056trl c1056trr (by decide +kernel) c1056trl_closed c1056trr_closed
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 23940643457
noncomputable def c1057tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x70c3cf3d83d4000007003d86a17c00070c0003d83d4095dc3003cf3cf4025770c3cf3cf3d00001c3003cf60f5025770c00000f3d0002577003cf6212c0095dc3cf3d884b002577000000212c0000000000000c0095dc30000000f100095dc0003d884b095dc30000f3cf40
noncomputable def c1057tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x7210003d851a4001c8403cf6146925772100f3cf418495dc8400003d0612577210003cf418495dc84f3cf3d06100001c00f60f60c402577003cf3d8310095dc3cf3cf60c402577000003d831257721000000100400000000000c4010095dc0003cf60c4000070f3d83d831
noncomputable def c1057tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 7762038137212) c1057tll c1057tlr
noncomputable def c1057trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x95dc3cf3d0321800007003d850c860095dc0003d03218000000f60f61a720095dc000004321802577003cf40c8600025700f3d869c800095cf3d82dc4e0002570003d869c800095c00002dc4e0000000000c41808000000f61a7dc2600025700f60b713800095cf3cf61a72
noncomputable def c1057trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x95cf3d83d3630000093d83d85dac000024f3d869f5f0095d33cf3d82cfc00002403d869f5f00025700f60f4d8c00002400031171b0095d30003d82cfc02574c000000b0f000000003106240c00000183d8689030002570000034c4c02574c03cf60b3f
noncomputable def c1057tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 7762038033542) c1057trl c1057trr
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 501717627442281) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 6 0x3cf61a00f61a3d83d83cf3d800f3d80003d83cf60f00f60f3cf3cf00f3cf0003cf00000f0000c4000003000000), (unpackWindows 5 4 6 0x95dc00001c000257000009000000), c1057t⟩
theorem c1057tll_closed : every (GhostNGram.checkLocal c1057M c1057S 3) c1057tll.values = true := by
  decide +kernel
theorem c1057tlr_closed : every (GhostNGram.checkLocal c1057M c1057S 3) c1057tlr.values = true := by
  decide +kernel
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 3) c1057tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 7762038137212) c1057tll c1057tlr (by decide +kernel) c1057tll_closed c1057tlr_closed
theorem c1057trl_closed : every (GhostNGram.checkLocal c1057M c1057S 3) c1057trl.values = true := by
  decide +kernel
theorem c1057trr_closed : every (GhostNGram.checkLocal c1057M c1057S 3) c1057trr.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 3) c1057tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 7762038033542) c1057trl c1057trr (by decide +kernel) c1057trl_closed c1057trr_closed
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 3) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 501717627442281) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 23943851217
noncomputable def c1058tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32014d7000038b418e00709d8063836c276018e35b09d8ae3801b5b02b8e0dad6c000000000602b8e0000180ae38000db02b8e35ad6c0
noncomputable def c1058tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x30d84e1c535c0dad8714d70d6b61c400c0e138710030d85b9b535c00038714d7036c38b535c35b0e2d0030385b9b535c006d871
noncomputable def c1058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1330366582317) c1058tll c1058tlr
noncomputable def c1058trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1385920c09ab5b0b62000109c2d880000c86483026ad82f0f809a8070b6200010b6f09809a800bc3e026a382f0f809a8db0b62
noncomputable def c1058trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1309c2b6d357b5b05cf0012385b75c004b616dd7026ad84df0d35780705cf026a000de4c0048064a9b026a384df0d3578db05cf
noncomputable def c1058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329158161807) c1058trl c1058trr
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1b0b0e166c26384e13835b01b6001c1ad68dad00da01900018000), (unpackWindows 5 3 5 0x26b8003004d40048000), c1058t⟩
theorem c1058tll_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tll.values = true := by
  decide +kernel
theorem c1058tlr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlr.values = true := by
  decide +kernel
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1330366582317) c1058tll c1058tlr (by decide +kernel) c1058tll_closed c1058tlr_closed
theorem c1058trl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trl.values = true := by
  decide +kernel
theorem c1058trr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trr.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329158161807) c1058trl c1058trr (by decide +kernel) c1058trl_closed c1058trr_closed
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 23956643237
noncomputable def c1059tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c03f0cfc333000c30300cc00f0
noncomputable def c1059tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc13307cc10f07f0cf03030c3c300c1
noncomputable def c1059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c1059tll c1059tlr
noncomputable def c1059trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f338fceff3bf0e0c0830e3c38cce
noncomputable def c1059trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf3f0ccf33fccfff3
noncomputable def c1059tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1059trl c1059trr
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1059t⟩
theorem c1059tll_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tll.values = true := by
  decide +kernel
theorem c1059tlr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tlr.values = true := by
  decide +kernel
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c1059tll c1059tlr (by decide +kernel) c1059tll_closed c1059tlr_closed
theorem c1059trl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059trl.values = true := by
  decide +kernel
theorem c1059trr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059trr.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1059trl c1059trr (by decide +kernel) c1059trl_closed c1059trr_closed
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 23956643257
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce333bf020c08f02030bf0c030430c00c03303c330c1
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3ff3cc03f30fcf33fccfc3300ccc330ccccf3
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 23956643277
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3380c2c308ccefc300c100c030c3c30302
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f33cfcf3f0fcf3330cfc330ccff33
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 23956643337
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3023c33f0c0307c0c00c000c303030c
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccfcf3f0ffc33f33803330ccf33
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 23956643377
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302003bf0c0304002f03030c00c000c3030f0c
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf33fccfcf300ccc33f038ccef33bc33
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 23956643397
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef33830203080ce3c33f0c00c03300c300c1
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcffcf300fcc3f3ccff3330cfc330ccccf3
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 23956643457
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3023307cc1fc07c013c040c1fcf033c3cf0c3c00c003cf0f0c01
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff3cfc3f3cccc33f0cff33f33bf0e333830e303bc0e3c38033
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 23956643477
noncomputable def c1066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338cce0308cc2f30bf3c030433c00c03303cf0302
noncomputable def c1066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff3cfc3f0cfcf33fccfc3300ccc330ccccf3
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1066t⟩
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tl.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tr.values = true := by
  decide +kernel
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 23956643497
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338302333bf3c00c033c3cf00c1
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fff3330cfc333ccccf3
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 23956643537
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30203043c13ff3cfc0ff3ffc03f0f3cfcf03f000c00f00cf0cfc
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cffcef338fce00cff33
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 23956643577
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333830203080ce3cf3f3c00c03300cf00c1
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfccf3f3cfc3f0cccf3300ccc33f0cff33
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 23956643597
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cffce00cc3ce333bcce3f383c203043023cf00300cc033cfcf00ce
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3fff3ff0fcf3f03ffff3f3ccff303cc3333ccff3333ccc3f
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 23972643257
noncomputable def c1071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc23c0bf02f00b0c13008302cc07f0cc007c0c00c0c0c3c300c1
noncomputable def c1071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fff3f00fccf3f3ccc3f3ccfc330ccc03333fbcfe30cff33
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1071t⟩
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tl.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tr.values = true := by
  decide +kernel
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 23972643277
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0c0b302c3080c100c3c0cfc33002
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 23972643337
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f80c10c0bc0c00c000c3033f0c
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 23972643477
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc203fbc020c0bf023cf3f3c00c0c3cf0f00c1
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcf330ffc3ff0ccf33f3f803330cff33
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 23972643537
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30233f80c13ff3ffc0f04cfcf3f3c3c00c03f0fcf03fc
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc0333ffbffe30cff33
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 23975851217
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0fc33333c3cff0fefccf8f0fe030cc333efc03403023c3040030f00c000c1fc304f33e
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 23988643237
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0fe30c0bc30200c0800c1c030703023cf3033ccccf30c0cc000c3000cf0333f3cc
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f3c3cff0f33cccc3333ccccff3333f0cc3c33cf0cccc33030cf0c33f30cffc33
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 23988643297
noncomputable def c1078tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203043c10c08fcc00c03f00f33fcc
noncomputable def c1078tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccffefff8cfe3f0bfc203fbcfe
noncomputable def c1078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1078tll c1078tlr
noncomputable def c1078trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3ccff3ffcff33f0cc3333ccccf3
noncomputable def c1078trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ffcfff0ff3cfff3f03ffcff
noncomputable def c1078tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c1078trl c1078trr
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1078t⟩
theorem c1078tll_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tll.values = true := by
  decide +kernel
theorem c1078tlr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tlr.values = true := by
  decide +kernel
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1078tll c1078tlr (by decide +kernel) c1078tll_closed c1078tlr_closed
theorem c1078trl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078trl.values = true := by
  decide +kernel
theorem c1078trr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078trr.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c1078trl c1078trr (by decide +kernel) c1078trl_closed c1078trr_closed
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 23988643337
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc08cfeff303cc3f300c13c33c0c0c3000c00c03303033f0c
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc0333ffbffe30cff33
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 23988643377
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfbf3e0c080c10f0433e3f33ccc0f300cc00c00f03333fcc
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cfffef3f8ffe00cff33
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 23988643397
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333ffbffe33f80c203fbcfe0f07fcc03043cc00c03f03f30302
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f3fcccf3f3ccf33f0cc333fccfff3
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 23988643477
noncomputable def c1082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffcf3f0fcf3330cfc33fccfcfe0c08cfefff00300ff0ffc0304033
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1082t⟩
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  decide +kernel
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 23988643497
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffefffbcfe0c08cfe0ffbffc03043fc00c03f03ff03c1
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffcf3ffccf3330cfc33fccfc3f
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 23988643537
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe3ff83c10c08cfe3ff3ffc00c03f00ff00c1
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f3ccff3300ccc33f0cfcf3
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 23988643577
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbffef3f83c233f83fe0f07ffc03043fc00c03f03ff0302
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f3fcfff3fcfff3333cc33330cfc333ccfcf3
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 23988643597
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cfffe00cc3fe33fbcfe3ff830203043c13ff00300fc03fcfff03c2
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3ffcffcff3fcfcf30fcff330cccf3333cfff3
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part134
