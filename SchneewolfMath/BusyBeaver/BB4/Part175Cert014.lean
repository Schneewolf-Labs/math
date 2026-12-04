import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c894M : Machine 4 := unpackMachine4 4260701217
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3e000cf020008c020c08c3e
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 4644701217
noncomputable def c895tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f7b807243d05ee000df06f77800391d000001c9054002800391d05ee01c90f40000e4828100008a50a06ef380001800000000060005380001800000000ca040005294281
noncomputable def c895tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x17bd2947c1bdef4a51f06f7ba2947c1002e8a51f0417ba2947c1002f4a51f0400bc9147c105ef2451f0400b80727c105ee3921f06f7b8e487c1bdee01c9f06f7bc9147c1
noncomputable def c895tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262967199681) c895tlll c895tllr
noncomputable def c895tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xbd294a5d05ef4a52976f7ba294a5d002e8a5297417ba294a5d00014a5297417bc914a5dbdef24529740004914a5d05ee3922976f7b8e48a5d002f24529740002294a5d
noncomputable def c895tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1524520c81754914832bdd439220c80050072832bdd401ca0c81750003832bdd4000e0c80028072622000a0000e3af77800038ebdde01c98881750e48832
noncomputable def c895tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263053777501) c895tlrl c895tlrr
noncomputable def c895tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3101985373) c895tll c895tlr
noncomputable def c895trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x177c914652bddf245194af778e48652bdde000d9281778e48652000b24519481755294832bdd54a520caf75229483200148a520c8175229483200154a520c8177800364a
noncomputable def c895trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbdee01c2eac00bc910bab00014a3145c00b8070bab05ee01c2eaef77d2946520000393145c002d29465205de8a5194af77a29465205df4a51948000228c517
noncomputable def c895trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 707348050) c895trll c895trlr
noncomputable def c895trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f7bd290bab002e01b14fc00bd290babbdee8a42eac0005290bab05ef4a42eac0002290bab002e8a42eac17b8e50babbdef2442eac0000e50babbdee3942eac17ba290bab
noncomputable def c895trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5ef4a314fef7bd28c53f05ee8a314fef7ba28c53f002f4a314fc17b8e4c53fbdee39314fc17bc90c53fbdee01b14fc00bc90c53fbdef24314fc00ba28c53f
noncomputable def c895trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101871699263) c895trrl c895trrr
noncomputable def c895tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101947870123) c895trl c895trr
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261298985010) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x14a5114a491400e439200018000), (unpackWindows 6 3 5 0x2f7b82f7002f7bbc0028000), c895t⟩
theorem c895tlll_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tlll.values = true := by
  decide +kernel
theorem c895tllr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tllr.values = true := by
  decide +kernel
theorem c895tll_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262967199681) c895tlll c895tllr (by decide +kernel) c895tlll_closed c895tllr_closed
theorem c895tlrl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tlrl.values = true := by
  decide +kernel
theorem c895tlrr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tlrr.values = true := by
  decide +kernel
theorem c895tlr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263053777501) c895tlrl c895tlrr (by decide +kernel) c895tlrl_closed c895tlrr_closed
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3101985373) c895tll c895tlr (by decide +kernel) c895tll_closed c895tlr_closed
theorem c895trll_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trll.values = true := by
  decide +kernel
theorem c895trlr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trlr.values = true := by
  decide +kernel
theorem c895trl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 707348050) c895trll c895trlr (by decide +kernel) c895trll_closed c895trlr_closed
theorem c895trrl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trrl.values = true := by
  decide +kernel
theorem c895trrr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trrr.values = true := by
  decide +kernel
theorem c895trr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101871699263) c895trrl c895trrr (by decide +kernel) c895trrl_closed c895trrr_closed
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101947870123) c895trl c895trr (by decide +kernel) c895trl_closed c895trr_closed
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 2) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261298985010) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 4772701217
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0830cdf000800f1000c0f030030c4030d
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cf0f3fc03c0c330c0f8f033fc0cc3333
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 4964701217
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3e00ccf020008c020c08c3e
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 5028701217
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf80330ccc0c230083023c08c3e
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 5092701217
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00cc0f30fccc3e30083023c08f3e
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 5284701217
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c33020c0f80303003c4030d000c0f030030c430cd
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 2) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 5348701217
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3e000c30303083c230083023c08c3e
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 5540701217
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0030c0cc3e3f34c023c08f3e
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 5924701217
noncomputable def c903tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7562000ecb40ea80768b1000001d9856aea80008a1000a000ecb4000000328100003b30a06b158000180000000006000558000180abaa0000a06aea800040d
noncomputable def c903tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3aa000e365d528000302755c00231540070eccc55755c3b33156aead998db903aa01d99140005998db903aa04636e6aea8118db903ab66636e6aea8076645
noncomputable def c903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2949166622897) c903tll c903tlr
noncomputable def c903trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x755c0002a6c0ea800674703aa0019c5eaea800671700003b49c5dd5d800896200363b325880028076932000a0001639d58800058e7562000e569d5d8ecc962
noncomputable def c903trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ab6649dbeaead99276f03aa0449dbeaea811276f00016649dbc0070eccacb755c3b32b2dd570003acb03aa01c9d1eaea8072747755c0022b2c0070076acb
noncomputable def c903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2949166163783) c903trl c903trr
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016621363970) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x761d9800200018000), (unpackWindows 7 3 5 0x157540eabab1755c00380028000), c903t⟩
theorem c903tll_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tll.values = true := by
  decide +kernel
theorem c903tlr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tlr.values = true := by
  decide +kernel
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2949166622897) c903tll c903tlr (by decide +kernel) c903tll_closed c903tlr_closed
theorem c903trl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trl.values = true := by
  decide +kernel
theorem c903trr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trr.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2949166163783) c903trl c903trr (by decide +kernel) c903trl_closed c903trr_closed
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 2) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016621363970) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 5988701217
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f00c3c03330c308303e003cc030d0c3340c31000c0f030003c43302
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 2) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 6244701217
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0330cccc3e3f34c023c08f3e
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 6308701217
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0330cccc3e3008f020308f3e
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 7716701217
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30f8f3e3008ccd3f34f0203c7ff000c7f3000c3c30f3c030d
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 10340701217
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30dffc003103c7f3000c3c300cc3cf0
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3e000cf023f340023008c3e
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 10404701217
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333433103c430df3c3ff000c3c30fcc0031
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf3e000c00f3308fc20008c023c08c3e
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 10660701217
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3e000cf023f340023008c3e
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 11044701217
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f340cd33340f10cc4f310c34031f3c3ff03cc003030c3c30fcc0c31
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cc0f0c3c03330f8f3e003ffc2f308fc2fc08c02f008f02330803e
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 11364701217
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3e00ccf023f340023008c3e
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 11428701217
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf80330ccc0c20008c023c08c3e
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 11620701217
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ff000c7f3000c3c300cc3cf0
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3e000cf023334fcd3008c3e
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 11684701217
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333433103c430df3c3ff000c3c30fcc0031
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3cf8003003cfc23008f023308c3e
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 11940701217
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf3e000cf023f34c0230f830d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 12324701217
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcd3cc40f10c37ff000c7f3000c3c30f3c0c31
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3cf3e00cc00ff30bfc2f008f02fc08c3e
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 12644701217
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf3e00ccf023f34c0230f830d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 12708701217
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0330cccc3e3008f020308f3e
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 15396701217
noncomputable def c920tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800381d00008948a040004a52281000001c105400000032810000000060005380001805bce00006000000e08281
noncomputable def c920tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a25292d02d7044a4b56b5c11292d0000894a4b4000411292d001638224b40b58e0892d5ad638224b4005c11292d
noncomputable def c920tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1561086408733) c920tlll c920tllr
noncomputable def c920tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16b58e087b102d6000dec56b580037b102d63821ec40b5ca5292d5ad6894a4b40004a5292d0017294a4b56b5ca5292d
noncomputable def c920tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x172949ec40b5a2527b15ad68949ec56b5c1127b15ad601c1ec4005c1127b102d70449ec4005a2527b1
noncomputable def c920tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476855729) c920tlrl c920tlrr
noncomputable def c920tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48757025069) c920tll c920tlr
noncomputable def c920trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16b78003642000a01c18896b7807062202de000d908002800038e5ad72949ec40b5807043d5ad601c10f56b7800038e
noncomputable def c920trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb29499280b7a25264a5ade89499296b7c11264a5ade3821928002c11264a02df0449928002a25264a
noncomputable def c920trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49272620618) c920trll c920trlr
noncomputable def c920trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb5c10c5bf02d601b16fd6b5806c5bf001704316fc0004a4c5975adf29499280000e0c5970000893165c005806c5bf
noncomputable def c920trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5ad729316fc005ca4c5bf02d729316fc0b5a24c5bf02d638316fd6b58e0c5bf001689316fd6b5a24c5bf
noncomputable def c920trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560617731519) c920trrl c920trrr
noncomputable def c920tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49335838282) c920trl c920trr
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48798967729) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x12949129411200e038200018000), (unpackWindows 6 3 5 0x16b7ad6b02d6002c0028000), c920t⟩
theorem c920tlll_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tlll.values = true := by
  decide +kernel
theorem c920tllr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tllr.values = true := by
  decide +kernel
theorem c920tll_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1561086408733) c920tlll c920tllr (by decide +kernel) c920tlll_closed c920tllr_closed
theorem c920tlrl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tlrl.values = true := by
  decide +kernel
theorem c920tlrr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tlrr.values = true := by
  decide +kernel
theorem c920tlr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476855729) c920tlrl c920tlrr (by decide +kernel) c920tlrl_closed c920tlrr_closed
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48757025069) c920tll c920tlr (by decide +kernel) c920tll_closed c920tlr_closed
theorem c920trll_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trll.values = true := by
  decide +kernel
theorem c920trlr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trlr.values = true := by
  decide +kernel
theorem c920trl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49272620618) c920trll c920trlr (by decide +kernel) c920trll_closed c920trlr_closed
theorem c920trrl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trrl.values = true := by
  decide +kernel
theorem c920trrr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trrr.values = true := by
  decide +kernel
theorem c920trr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560617731519) c920trrl c920trrr (by decide +kernel) c920trrl_closed c920trrr_closed
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49335838282) c920trl c920trr (by decide +kernel) c920trl_closed c920trr_closed
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48798967729) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 18084701217
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c3430cd00c34c0f1f03c4c30dff0c73c313f0c40c31000c0f0300f0c400f1
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc3fff0fc3c3ffcc0c0c3fcf0ff303e0cc0ff3020cc08f3020c0f8f303
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 2) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 2) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 2) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 18148701217
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3e300cf03c30b3c2300b3023c08c3e
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 18660701217
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc333cccc3e3f34c023c08f3e
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 18724701217
noncomputable def c924tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb8c914b2d8ae32452cb5716800391d000001c9054002800391d00012452cb40000e4828100008a58a062d380001800000000060005380001800000000ca040005a96281
noncomputable def c924tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22b880036c902e23921b45715da96a455c568a5a914005da96a4502e2000db240058e48a455c5639229140b8807243502e34b52cb62b8d2d4b2d8ae201c90d4005a296a45
noncomputable def c924tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86854445) c924tll c924tlr
noncomputable def c924trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1716d2d475a0000393965d716c91475a5c5a01c9c88002c91475a000b4b51d68002800038e5c5a0000e380b8da966d102e28a59b462b8a2966d18ae36a59b440028072722
noncomputable def c924trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5d2d48bb5c574b522ec005c9148bb001601ca2ed71580728bb5c5724522ee2b8a28e5b702e36a396de2b88e4e5b700016a3965c0b88e4e5b702e28a396de2b8da8e5b7
noncomputable def c924tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36234647) c924trl c924trr
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386003527377) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb52c8a5a96a491400e439200018000), (unpackWindows 7 3 5 0x115c40b8ae2d5c56002c0028000), c924t⟩
theorem c924tll_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tll.values = true := by
  decide +kernel
theorem c924tlr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tlr.values = true := by
  decide +kernel
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86854445) c924tll c924tlr (by decide +kernel) c924tll_closed c924tlr_closed
theorem c924trl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924trl.values = true := by
  decide +kernel
theorem c924trr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924trr.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36234647) c924trl c924trr (by decide +kernel) c924trl_closed c924trr_closed
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386003527377) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 18788701217
noncomputable def c925tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad5e000e0740004256b2d000001c1054002800381d5d5e000e0740000e0828100012b58a06af380001800000000060005380001800000000ca040005ad6281
noncomputable def c925tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xbac256b555d6b095ad5575a8e12b55ad6a384ad54005c256b55ad6a01c24f40058e12b5500016b5acb40ba807093d5d6a01c24f40ba8e12b55
noncomputable def c925tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78474029) c925tlll c925tllr
noncomputable def c925tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1757800038ead5e0000e3975adad6b55ad6b6b5ad54002800038ead6b2b5ad54005dad6b5500172b5ad540bacad6b555d6b2b5ad540badad6b55
noncomputable def c925tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1757c25665aad5f095996ab578e1265a000b09599680b7c25665aad5e01c19280b78e1265a02de000d90ab5780036425d5e01c19297578e1265a
noncomputable def c925tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671548962) c925tlrl c925tlrr
noncomputable def c925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979300469589) c925tll c925tlr
noncomputable def c925trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ea000deceb5a80037b30000383165c0004acc59700016b3165c0b7dad665a5d5f6b5996ab57cad665a02df2b59969757cad665a000b6b5996ab57dad665a
noncomputable def c925trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5cad67b302eb2b59ecc0bac2567b35d6b0959eceb5ac2567b35d6a3849eceb5a8e127b35d6a01c1eceb5a80707b302ea3849ecc005c2567b3
noncomputable def c925trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476855731) c925trll c925trlr
noncomputable def c925trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x175a8e0cabfad6a3832afd75a806cabfad6a01b2afc0ba8e0cabf5d6b6b59eceb5adad67b3ad6b2b59ecc005dad67b302eb6b59ecc005806cabf
noncomputable def c925trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x175adaccabfad6b6b32afeb5acaccabf00176b32afc0badaccabf00172b32afc0bacaccabf02eb0932afd75ac24cabfad6b0932afd75acaccabf
noncomputable def c925trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1545915071) c925trrl c925trrr
noncomputable def c925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1604919846835) c925trl c925trr
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749561434) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x16b5a56b42561c2401c00018000), (unpackWindows 8 3 5 0xad6abad40bad6af5d5e002c0028000), c925t⟩
theorem c925tlll_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tlll.values = true := by
  decide +kernel
theorem c925tllr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tllr.values = true := by
  decide +kernel
theorem c925tll_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78474029) c925tlll c925tllr (by decide +kernel) c925tlll_closed c925tllr_closed
theorem c925tlrl_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tlrl.values = true := by
  decide +kernel
theorem c925tlrr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tlrr.values = true := by
  decide +kernel
theorem c925tlr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671548962) c925tlrl c925tlrr (by decide +kernel) c925tlrl_closed c925tlrr_closed
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979300469589) c925tll c925tlr (by decide +kernel) c925tll_closed c925tlr_closed
theorem c925trll_closed : every (GhostNGram.checkLocal c925M c925S 2) c925trll.values = true := by
  decide +kernel
theorem c925trlr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925trlr.values = true := by
  decide +kernel
theorem c925trl_closed : every (GhostNGram.checkLocal c925M c925S 2) c925trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476855731) c925trll c925trlr (by decide +kernel) c925trll_closed c925trlr_closed
theorem c925trrl_closed : every (GhostNGram.checkLocal c925M c925S 2) c925trrl.values = true := by
  decide +kernel
theorem c925trrr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925trrr.values = true := by
  decide +kernel
theorem c925trr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1545915071) c925trrl c925trrr (by decide +kernel) c925trrl_closed c925trrr_closed
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1604919846835) c925trl c925trr (by decide +kernel) c925trl_closed c925trr_closed
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 2) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749561434) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 20516701377
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc00c7c0cfc33ccc03c3cf000c3c30fcc3ff0
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe00fcc3e3cf8cfe3f34c020fc430d3334f02
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 20516701577
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7c3cfcf3cfc03c3cf000c3c30fcc3ff0
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe00fcc3e3cf8cfe3f34c020fc430d3334f02
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 21796701217
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30f8f3e3008ccd3f34f0203c7ff000c7f3000c3c30f3c030d
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 23204701217
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf100c340c313cfc0fff0003c4ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303030fc333e0c0f83c3e0fcf833020fc0833cd0c3343ccd0ff3400c2
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 2) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 23268701217
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3e0c0c3c23008f020308c3e
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 23332701217
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd30080f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3c300fc33f3cf830303083c230f80c3
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 23460701217
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3e0c0c0c23f34c023c08c3e
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 23524701217
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3e0c0c0c23f34c023c08c3e
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 23588701217
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf80030c0c0c20008c023c08c3e
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 23652701217
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0030c0cc3e3008f020308f3e
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 23780701217
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc34ccd00c433103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcc3e3cf83330308cc23f34c023c08fc2
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 23844701217
noncomputable def c937tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c937tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc343cf103034030d030c400f1fcfc3fff0000c430f1
noncomputable def c937tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c937tll c937tlr
noncomputable def c937trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0830020f00833023f334f3cd0c334f0cd0f334ffcd
noncomputable def c937trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3fcf80333000fcfc3e0c0f8f03e0f0f8f33e
noncomputable def c937tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c937trl c937trr
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c937t⟩
theorem c937tll_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tll.values = true := by
  decide +kernel
theorem c937tlr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tlr.values = true := by
  decide +kernel
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c937tll c937tlr (by decide +kernel) c937tll_closed c937tlr_closed
theorem c937trl_closed : every (GhostNGram.checkLocal c937M c937S 2) c937trl.values = true := by
  decide +kernel
theorem c937trr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937trr.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c937trl c937trr (by decide +kernel) c937trl_closed c937trr_closed
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 2) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 23908701217
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf833300fcfc23c080c23308c3e
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 24164701217
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3e0ccc0c23f34c023c08c3e
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 24228701217
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3e0ccc0c23f34c023c08c3e
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 24292701217
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ccc0f30fccc3e3008f020308f3e
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 24548701217
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc340cd0cc7ff000c40f1f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfcf3e30f833e030ccc23f08c020f34fcd3c0803e
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 24740701217
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ff000c7f3000c3c300cc3cf0
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3e030cf023334fcd3008c3e
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 25188701217
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf3e03ccf023f34c0230f830d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 25508701217
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf833303cc3c23008f020308c3e
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 37021217
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f8f3e30c8ccd3f34f3203c7ff000c7f3000c3c30f3c030d
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 37181217
noncomputable def c947tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000e074000390e4150001043905400000704150000000ca0400021c82810000000060005380001806ace00006000000e08281
noncomputable def c947tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b568721cd5ab6807042d000a8721cd4ad5a1c8735015b04390b5ab6c10e42d5b56000e074056b90e42d6adae4390b4056807042d
noncomputable def c947tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744505751581) c947tll c947tlr
noncomputable def c947trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b560000e3805680035c16ada000d704002800038e6ada87216e40568e085b92b563821cd56d58e08735015a87216e5ab68e085b9
noncomputable def c947trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16d580706a25b570439a8800280706a22b5601c1a88002c10e6a2000ae439a88ad5b90e6a25b56e439a88ad5c10e6a2
noncomputable def c947tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569139458958) c947trl c947trr
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685803317) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1c2087390e1c1087200018000), (unpackWindows 6 3 5 0x1ab680ad5b5656ac0028000), c947t⟩
theorem c947tll_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tll.values = true := by
  decide +kernel
theorem c947tlr_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tlr.values = true := by
  decide +kernel
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744505751581) c947tll c947tlr (by decide +kernel) c947tll_closed c947tlr_closed
theorem c947trl_closed : every (GhostNGram.checkLocal c947M c947S 2) c947trl.values = true := by
  decide +kernel
theorem c947trr_closed : every (GhostNGram.checkLocal c947M c947S 2) c947trr.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569139458958) c947trl c947trr (by decide +kernel) c947trl_closed c947trr_closed
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 2) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685803317) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 37341217
noncomputable def c948tll : GhostNGram.LocalTree 4 := unpackTree4 3 4 4 11 0x1400f9d5bb003e7400333215000ecc8540000fa150000035040033214100000030015c000c0bb7000300000fa141
noncomputable def c948tlr : GhostNGram.LocalTree 4 := unpackTree4 3 4 4 11 0x16cfb32d5bb3eccb56efb332dbbbecccb4014fb32dbbbccccb4017b332d005ccccb416f3332d5bbccccb416fb332d
noncomputable def c948tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 4 12595498909) c948tll c948tlr
noncomputable def c948trl : GhostNGram.LocalTree 4 := unpackTree4 3 4 4 11 0x16f332f25bbcccbc8017332e2005eccb880140fae20050007396ec001ce05b03ecb56ec0fb2dbbb03ecb6eec001ce
noncomputable def c948trr : GhostNGram.LocalTree 4 := unpackTree4 3 4 4 10 0xbbb003be96ec0faf2bbb03ebc816c00efa05b3ecbc96ecfb2f205beccbc96efb32f2bbbeccbcaeecfb2f2
noncomputable def c948tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 4 12598850290) c948trl c948trr
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 4 12596523821) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 4 0x3e3ececcccc003000), (unpackWindows 5 3 4 0xbbb5bb05b005000), c948t⟩
theorem c948tll_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tll.values = true := by
  decide +kernel
theorem c948tlr_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tlr.values = true := by
  decide +kernel
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 4 12595498909) c948tll c948tlr (by decide +kernel) c948tll_closed c948tlr_closed
theorem c948trl_closed : every (GhostNGram.checkLocal c948M c948S 2) c948trl.values = true := by
  decide +kernel
theorem c948trr_closed : every (GhostNGram.checkLocal c948M c948S 2) c948trr.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 4 12598850290) c948trl c948trr (by decide +kernel) c948trl_closed c948trr_closed
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 2) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 4 12596523821) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 101501237
noncomputable def c949tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3300cf033ff00fc33f000330f0fcc00f00cc0030c0c3c30ccc3cf0
noncomputable def c949tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1c3c4cf1f0c703130c40f1ff303cccf330ccfc300ccf330031
noncomputable def c949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c949tll c949tlr
noncomputable def c949trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdf334fcdfc3730d3c34ccdf03700d3037ff1cfc4ff1003430d
noncomputable def c949trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3fc0fcc3fffbcfe3ffbc03fcfbc3e3cfbf32f0c8f3230f8cfe
noncomputable def c949tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c949trl c949trr
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c949t⟩
theorem c949tll_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tll.values = true := by
  decide +kernel
theorem c949tlr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tlr.values = true := by
  decide +kernel
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c949tll c949tlr (by decide +kernel) c949tll_closed c949tlr_closed
theorem c949trl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949trl.values = true := by
  decide +kernel
theorem c949trr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949trr.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c949trl c949trr (by decide +kernel) c949trl_closed c949trr_closed
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 101501257
noncomputable def c950tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xed6d8862700b5b62189c07d6d8862700fd6800018000000000600a740000180015a0000600b5b000050c
noncomputable def c950tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xed6c39ea700b5b0e7a9c07d6c39ea701f5b007a9c07d6da862703b5b6a189c02d6c01ea703b5b007a9c0
noncomputable def c950tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780453120448) c950tllll c950tlllr
noncomputable def c950tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaf5b3d42782bd6c3109e0af5a3d42781f5b4e7a9c07d6d09ea703b5b427a9c02d6d39ea703b5b4e7a9c0
noncomputable def c950tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca06bd6ce739e8ad940000a06bd68e739e8af5a01ce7a2bd6e2139e8af5ba84e7a2bd6c2739e8
noncomputable def c950tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3012516919784) c950tllrl c950tllrr
noncomputable def c950tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780411578816) c950tlll c950tllr
noncomputable def c950tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d6d0c41ea6ca28f50c1d514e000fa86b656a1881500003d40a0400062188150001a862054000007a815
noncomputable def c950tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d7ba84f4d5f5ee213d35ed7b884f4d7b5e8073d3529fa000f4d4b5e8073d357d7a01cf4d4b5ee213d35
noncomputable def c950tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671104309) c950tlrll c950tlrlr
noncomputable def c950tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7d7b0c43156b67c310c552d7b0c43154b5b6a1883ded7b39cf4d4b5b621883d000b0c43154b5ece73d357d7b09cf4d7b5ec273d35ed7a39cf4d7b5eea13d352d7a39cf4d5f5e8e73d352d7b09cf4d5f5ece73d35
noncomputable def c950tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2155782159669) c950tlrl c950tlrr
noncomputable def c950tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70320769) c950tll c950tlr
noncomputable def c950trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb3eb0c4fb6405ac310ed9016b0c4fb65f5ecf50c55000b3d43156b67cf50c552d7b3d43157b5ecf50c55
noncomputable def c950trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb3eb88621d6bdacf53ed9016b88621d405acf53ed9016a3d4fb66cfa8f53ed9af6a3d4fb66cfacf53ed9
noncomputable def c950trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3013660983001) c950trlll c950trllr
noncomputable def c950trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16b09ea1d6cfa8e7a875af6a39ea1d5453807a875016ba8621d6cfaea18875af6ba8621d405a8e7a875
noncomputable def c950trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb8862b08002800068e29fa0001a3abdace7a875af6b09ea1d405ace7a875b3eb39ea1d6ca28000382
noncomputable def c950trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3090969766005) c950trlrl c950trlrr
noncomputable def c950trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3013693507701) c950trll c950trlr
noncomputable def c950trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xed7b8861b38b5ee2186ce7d7b8861b38b5eea18ac22d7b8862b08002ea18ac2ad9fa862b08002807aac2
noncomputable def c950trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xed7a39e9b38b5e8e7a6ce7d7a39e9b39f5e807a6ce7d7ba861b3bb5eea186ce2d7a01e9b3bb5e807a6ce
noncomputable def c950trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781392643790) c950trrll c950trrlr
noncomputable def c950trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16a000edaecfacf50b63af6b3d42d8ebda8f50b63016a3d42d8ecfa8f50b63016b3d42d8ecfac310b63514e000100c05ac310b637d7b39e9b39f5ec27a6ceed7b09e9b38b5ece7a6ceed7b39e9b3abdac310b63
noncomputable def c950trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781351102158) c950trrl c950trrr
noncomputable def c950tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2982823430850) c950trl c950trr
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4079886601301) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4e7a84f439e803d6a18c43139ce1398e73d427884c039cf501ea10c400018000), (unpackWindows 14 3 5 0x3b5ebebd2d7a53f4b5b57b5b3ea02d6b67d6ca514f65140028000), c950t⟩
theorem c950tllll_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tllll.values = true := by
  decide +kernel
theorem c950tlllr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tlllr.values = true := by
  decide +kernel
theorem c950tlll_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780453120448) c950tllll c950tlllr (by decide +kernel) c950tllll_closed c950tlllr_closed
theorem c950tllrl_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tllrl.values = true := by
  decide +kernel
theorem c950tllrr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tllrr.values = true := by
  decide +kernel
theorem c950tllr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3012516919784) c950tllrl c950tllrr (by decide +kernel) c950tllrl_closed c950tllrr_closed
theorem c950tll_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780411578816) c950tlll c950tllr (by decide +kernel) c950tlll_closed c950tllr_closed
theorem c950tlrll_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tlrll.values = true := by
  decide +kernel
theorem c950tlrlr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tlrlr.values = true := by
  decide +kernel
theorem c950tlrl_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671104309) c950tlrll c950tlrlr (by decide +kernel) c950tlrll_closed c950tlrlr_closed
theorem c950tlrr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tlrr.values = true := by
  decide +kernel
theorem c950tlr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2155782159669) c950tlrl c950tlrr (by decide +kernel) c950tlrl_closed c950tlrr_closed
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70320769) c950tll c950tlr (by decide +kernel) c950tll_closed c950tlr_closed
theorem c950trlll_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trlll.values = true := by
  decide +kernel
theorem c950trllr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trllr.values = true := by
  decide +kernel
theorem c950trll_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3013660983001) c950trlll c950trllr (by decide +kernel) c950trlll_closed c950trllr_closed
theorem c950trlrl_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trlrl.values = true := by
  decide +kernel
theorem c950trlrr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trlrr.values = true := by
  decide +kernel
theorem c950trlr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3090969766005) c950trlrl c950trlrr (by decide +kernel) c950trlrl_closed c950trlrr_closed
theorem c950trl_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3013693507701) c950trll c950trlr (by decide +kernel) c950trll_closed c950trlr_closed
theorem c950trrll_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trrll.values = true := by
  decide +kernel
theorem c950trrlr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trrlr.values = true := by
  decide +kernel
theorem c950trrl_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781392643790) c950trrll c950trrlr (by decide +kernel) c950trrll_closed c950trrlr_closed
theorem c950trrr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trrr.values = true := by
  decide +kernel
theorem c950trr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781351102158) c950trrl c950trrr (by decide +kernel) c950trrl_closed c950trrr_closed
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2982823430850) c950trl c950trr (by decide +kernel) c950trl_closed c950trr_closed
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 2) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4079886601301) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 101501277
noncomputable def c951tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04b5b000050c7d6c000e7a0fd68000180000000006014740000180015a0000602bd6800050c
noncomputable def c951tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000f4d6bd6ea187a92d6da861ea5aa38003ea1000001ea057ad50f50c1dad943d43076ca38003ea1
noncomputable def c951tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16056961) c951tll c951tlr
noncomputable def c951trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x51fa0001a3ab650000382000a0001a3aca3807a8756bea01cfb66cfa8073ed96a8e01ea1d7ad50000382
noncomputable def c951trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16a000edadafa807ab43b3ea01ead0daa380004037d7a000db3bad78f50ae2ad9e3d42b8aca38000403
noncomputable def c951tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671591106) c951trl c951trr
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1408346635573) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf43d400018000), (unpackWindows 15 3 5 0xfaf547e96b6b3ead7d405ad6cfeb5f5eb6b6575aab28ed51c0028000), c951t⟩
theorem c951tll_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tll.values = true := by
  decide +kernel
theorem c951tlr_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tlr.values = true := by
  decide +kernel
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16056961) c951tll c951tlr (by decide +kernel) c951tll_closed c951tlr_closed
theorem c951trl_closed : every (GhostNGram.checkLocal c951M c951S 2) c951trl.values = true := by
  decide +kernel
theorem c951trr_closed : every (GhostNGram.checkLocal c951M c951S 2) c951trr.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671591106) c951trl c951trr (by decide +kernel) c951trl_closed c951trr_closed
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 2) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1408346635573) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 101501297
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f100c34fc31ff0c400f1030c70c31000c0f030f0033cc31
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc30c303ec000cf0c30cccb3332f0c3430cdcc337f332
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 2) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 101501337
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c30c30cd0ccc8303e030c400f1000c0f030f0030030d
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 2) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
