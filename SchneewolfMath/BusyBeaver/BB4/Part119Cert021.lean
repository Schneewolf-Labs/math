import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c1656M : Machine 4 := unpackMachine4 2604769597
noncomputable def c1656tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x8c53104f77ac4000045eeebde00008904f77ac40393104f77ac44c53104f77ac403931baf77ac44c531baf77ac40000004f776b8000000000018000000baf776b800089baf77ac48c531baf77ac4
noncomputable def c1656tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x4c62900013de000000000032010000400013de0001c900013de02262900013de0001c99eeebde0226299eeebde0226295eeebde04c6295eeebde0000049eeebde04c6299eeebde0
noncomputable def c1656tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1964392758752) c1656tlll c1656tllr
noncomputable def c1656tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x72631ddd7bba58a631ddd7bba58c5380000099d0000eddd7bba501131ddd7bba5000980000099d039380000099d000009eeed20100000ddd7b711000000027b7114c5380000099d
noncomputable def c1656tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x4c53804f775d58c53804f775d58c538baf775d50009804f775d50393804f775d500098baf775d503938baf775d5011310027bba5726310027bba58a6310027bba54c538baf775d5
noncomputable def c1656tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 60132146085) c1656tlrl c1656tlrr
noncomputable def c1656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1592709633) c1656tll c1656tlr
noncomputable def c1656trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x4c62904f778ae00004baf774b64c629baf778ae001c904f778ae2262904f778ae000040000048e001c9baf778ae03931000003824c531000003828c5310000038222629baf778ae
noncomputable def c1656trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x4c5310027b8de8c5310027b8de8c531ddd7b8de000890027b8de039310027b8de00089ddd7b8de03931ddd7b8de001c9000008ce22629000008ce4c629000008ce4c531ddd7b8de
noncomputable def c1656trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 17263195318) c1656trll c1656trlr
noncomputable def c1656trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x72631000134ee8a631000134ee8a6319eeeb4ee0000e000134ee01131000134ee0000e9eeeb4ee011319eeeb4ee011315eeeb4ee726315eeeb4ee8a6315eeeb4ee726319eeeb4ee
noncomputable def c1656trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x226299eef5c474c6299eef5c47226295eef5c474c6295eef5c47001c99eef5c472262900007c474c62900007c47000045eef5c27000049eef5c27001c900007c47001c95eef5c47
noncomputable def c1656trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 17179900967) c1656trrl c1656trrr
noncomputable def c1656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 61722244334) c1656trl c1656trr
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 588410520450) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x27bddd7b04f77baf77000139eeeb5eeeb00000), (unpackWindows 13 4 5 0x8a631726318c5314c53103931011310000e4c62922629001c9000890000400000), c1656t⟩
theorem c1656tlll_closed : every (GhostNGram.checkLocal c1656M c1656S 3) c1656tlll.values = true := by
  decide +kernel
theorem c1656tllr_closed : every (GhostNGram.checkLocal c1656M c1656S 3) c1656tllr.values = true := by
  decide +kernel
theorem c1656tll_closed : every (GhostNGram.checkLocal c1656M c1656S 3) c1656tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1964392758752) c1656tlll c1656tllr (by decide +kernel) c1656tlll_closed c1656tllr_closed
theorem c1656tlrl_closed : every (GhostNGram.checkLocal c1656M c1656S 3) c1656tlrl.values = true := by
  decide +kernel
theorem c1656tlrr_closed : every (GhostNGram.checkLocal c1656M c1656S 3) c1656tlrr.values = true := by
  decide +kernel
theorem c1656tlr_closed : every (GhostNGram.checkLocal c1656M c1656S 3) c1656tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 60132146085) c1656tlrl c1656tlrr (by decide +kernel) c1656tlrl_closed c1656tlrr_closed
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 3) c1656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1592709633) c1656tll c1656tlr (by decide +kernel) c1656tll_closed c1656tlr_closed
theorem c1656trll_closed : every (GhostNGram.checkLocal c1656M c1656S 3) c1656trll.values = true := by
  decide +kernel
theorem c1656trlr_closed : every (GhostNGram.checkLocal c1656M c1656S 3) c1656trlr.values = true := by
  decide +kernel
theorem c1656trl_closed : every (GhostNGram.checkLocal c1656M c1656S 3) c1656trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 17263195318) c1656trll c1656trlr (by decide +kernel) c1656trll_closed c1656trlr_closed
theorem c1656trrl_closed : every (GhostNGram.checkLocal c1656M c1656S 3) c1656trrl.values = true := by
  decide +kernel
theorem c1656trrr_closed : every (GhostNGram.checkLocal c1656M c1656S 3) c1656trrr.values = true := by
  decide +kernel
theorem c1656trr_closed : every (GhostNGram.checkLocal c1656M c1656S 3) c1656trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 17179900967) c1656trrl c1656trrr (by decide +kernel) c1656trrl_closed c1656trrr_closed
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 3) c1656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 61722244334) c1656trl c1656trr (by decide +kernel) c1656trl_closed c1656trr_closed
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 3) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 588410520450) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 2988785217
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3203f43fd30c803d00c0330030433d
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c03e33c83f23fc833e
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 3628785217
noncomputable def c1658tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f43c100c03f0030403d
noncomputable def c1658tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcbcf20fc80f2cff4c32f0c8cf2
noncomputable def c1658tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1658tll c1658tlr
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf0fcc0cff33cffef3f83fe03f803e30fbc3e33fbffe
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1658t⟩
theorem c1658tll_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tll.values = true := by
  decide +kernel
theorem c1658tlr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tlr.values = true := by
  decide +kernel
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1658tll c1658tlr (by decide +kernel) c1658tll_closed c1658tlr_closed
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 2988793217
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80fd0ff403d00c0330030433d
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c33e33c8ff200f80c3
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 5292769217
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc8c32cf04fc100f40c1c3070f000c00f000043c1
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33cccf003f00f033c003030c0fe00f8c3ec3fb0c3
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 5868689217
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c03cf000cc003e00cf8000f0c0c80cc1003340330000c030300030430f2
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 5868769217
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f430323ff070fc1f3f0400fdc0307c3f00030403f0000c03030c0fc00fc1
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc033cf0cff003f00330003c00cff0ff803fec0ff830fe000f8f03ecc3f80033
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 5868777217
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8fc103f70fdc3043c100c0c3003073c1
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f00f033f0cfc3f803300f8c3e03f800f
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 6188641217
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb3c13f04c3203070c100c00f0c3c03c1
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc03c0cfc33c03330f80fec3f800f
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 7724641217
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cff200f833e30c8f3200c03300304cf2
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 9068641237
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f200f83c30c040c100c000c0330c32
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 9068641277
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03c803e0f0c0c100c00cc0c04c32
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 9068641297
noncomputable def c1668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0f0c00f000c0f200f80c300c830103040cc00c000c0004c32
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1668t⟩
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  decide +kernel
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 9068641337
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc80c130c83cc00c03300330301
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c03e33c83f23fc833e
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 9132689217
noncomputable def c1670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc83cd30c80c100c03300c040cd
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c03e33c83f23fc833e
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1670t⟩
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 9196689217
noncomputable def c1671tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c80f0d0c0c800c1000c00c3000c04030d
noncomputable def c1671tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c800f23c3c83f323f0c833323ccc8ff32
noncomputable def c1671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1671tll c1671tlr
noncomputable def c1671trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf83c3e0ccf8303e3cfc8fff2000f80c3e
noncomputable def c1671trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c3ccf0cf3c30cf033f803c30033c0ccf
noncomputable def c1671tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1671trl c1671trr
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1671t⟩
theorem c1671tll_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671tll.values = true := by
  decide +kernel
theorem c1671tlr_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671tlr.values = true := by
  decide +kernel
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1671tll c1671tlr (by decide +kernel) c1671tll_closed c1671tlr_closed
theorem c1671trl_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671trl.values = true := by
  decide +kernel
theorem c1671trr_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671trr.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1671trl c1671trr (by decide +kernel) c1671trl_closed c1671trr_closed
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 9196769217
noncomputable def c1672tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf23f3c800f20c0c8f0323c3c803c100cf40301000c00cf0003040f3d
noncomputable def c1672tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf00f0c00cf0c33c3f3e003f8303e3ffc8003e0ccf80cfe
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1672t⟩
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672tl.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672tr.values = true := by
  decide +kernel
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 9388641217
noncomputable def c1673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cf00f83f23fc833e03c8c323cc830100c03300304cf2
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1673t⟩
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  decide +kernel
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 9708641237
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304f01fc040c1f33030100c300c3333301
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3fcfff3033c3f303cb0f200fb3f3
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 9708641277
noncomputable def c1675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbf0103070c10c0730100c0cccf330f01
noncomputable def c1675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3fcfff3033c3f3c3c803ec0fb3f3
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1675t⟩
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tl.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tr.values = true := by
  decide +kernel
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 9708641337
noncomputable def c1676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc80c130c8fcc00c030c3330301
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c03e33c83f23fc833e
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1676t⟩
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tl.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 9900689217
noncomputable def c1677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8f3203c830d00c03010304c32
noncomputable def c1677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3c3f33fc803e0cf80cf
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1677t⟩
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tl.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tr.values = true := by
  decide +kernel
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 9900769217
noncomputable def c1678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf23f3c800f20c0c8f0323c3c803c100cf40301000c00cf0003040f3d
noncomputable def c1678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c30cf00fcc00cf0f33c3f3e003f8303e3ffc8003e0ccf80cfe
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1678t⟩
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tl.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tr.values = true := by
  decide +kernel
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 10028649217
noncomputable def c1679tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d144400000032010001b68c806ee90007cd0000000006000001f6d18073a4001f3413790007cd0
noncomputable def c1679tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1120000e0937700f9749226e03e5d25ce700f9749bb9c03d249537700f4925226e03d2516ee700f9749
noncomputable def c1679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986154940709) c1679tll c1679tlr
noncomputable def c1679trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x14001f749378800089e011203eeed9ce4800089ebc620000e08002000048e00087db523aee4800089e
noncomputable def c1679trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4de2001e91dce48007a47bb92001e91c0020007a27bb9c001d39937700074e6226e001e3b800000fb6ab
noncomputable def c1679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986153968870) c1679trl c1679trr
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1965081756546) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1f67db40038000), (unpackWindows 10 3 5 0x89ba6f14ddd7739ce75dc9739202240020000), c1679t⟩
theorem c1679tll_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tll.values = true := by
  decide +kernel
theorem c1679tlr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tlr.values = true := by
  decide +kernel
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986154940709) c1679tll c1679tlr (by decide +kernel) c1679tll_closed c1679tlr_closed
theorem c1679trl_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679trl.values = true := by
  decide +kernel
theorem c1679trr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679trr.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986153968870) c1679trl c1679trr (by decide +kernel) c1679trl_closed c1679trr_closed
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1965081756546) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 10028657217
noncomputable def c1680tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff0cffc30ff033fc3cff030fc3c3f0000c003f0c0fc00ff0
noncomputable def c1680tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf030400c1c0304c0c1c0c04c301fffc0000100c07c301
noncomputable def c1680tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1680tlll c1680tllr
noncomputable def c1680tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc37ffc100034330d0ff073fc1c3f04cfc1f3f04ffc1
noncomputable def c1680tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f37c3cd03f370fcd00f3703cdfcc3400cdc0334c3cd
noncomputable def c1680tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c1680tlrl c1680tlrr
noncomputable def c1680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1680tll c1680tlr
noncomputable def c1680trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfbf032003cb00f2fff3400320ff373fcd3ff343032
noncomputable def c1680trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ff803fec0ff8c3fecc3f8f0fe3c0fbf03e0c3fbf0fe
noncomputable def c1680trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c1680trll c1680trlr
noncomputable def c1680trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffbcffe0fffb3ffe03ffb0ffeccff8f3fefcff8cffe
noncomputable def c1680trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33c00cfc033cf0cfc0fccc3f3003cf00f300fcfc3f3
noncomputable def c1680trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c1680trrl c1680trrr
noncomputable def c1680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1680trl c1680trr
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1680t⟩
theorem c1680tlll_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tlll.values = true := by
  decide +kernel
theorem c1680tllr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tllr.values = true := by
  decide +kernel
theorem c1680tll_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1680tlll c1680tllr (by decide +kernel) c1680tlll_closed c1680tllr_closed
theorem c1680tlrl_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tlrl.values = true := by
  decide +kernel
theorem c1680tlrr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tlrr.values = true := by
  decide +kernel
theorem c1680tlr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c1680tlrl c1680tlrr (by decide +kernel) c1680tlrl_closed c1680tlrr_closed
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1680tll c1680tlr (by decide +kernel) c1680tll_closed c1680tlr_closed
theorem c1680trll_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680trll.values = true := by
  decide +kernel
theorem c1680trlr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680trlr.values = true := by
  decide +kernel
theorem c1680trl_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c1680trll c1680trlr (by decide +kernel) c1680trll_closed c1680trlr_closed
theorem c1680trrl_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680trrl.values = true := by
  decide +kernel
theorem c1680trrr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680trrr.values = true := by
  decide +kernel
theorem c1680trr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c1680trrl c1680trrr (by decide +kernel) c1680trrl_closed c1680trrr_closed
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1680trl c1680trr (by decide +kernel) c1680trl_closed c1680trr_closed
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 10028697217
noncomputable def c1681tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d3c3400d3037c0d0c040c100c03f000043c1
noncomputable def c1681tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f233cbcf20cc8f3200c8c32f0cbf32
noncomputable def c1681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1681tll c1681tlr
noncomputable def c1681trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbf3e03f8cfef0f833effc803e30f8f3e
noncomputable def c1681trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf0fcc0cf3ffbffe03ccccf
noncomputable def c1681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1681trl c1681trr
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1681t⟩
theorem c1681tll_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tll.values = true := by
  decide +kernel
theorem c1681tlr_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tlr.values = true := by
  decide +kernel
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1681tll c1681tlr (by decide +kernel) c1681tll_closed c1681tlr_closed
theorem c1681trl_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681trl.values = true := by
  decide +kernel
theorem c1681trr_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681trr.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1681trl c1681trr (by decide +kernel) c1681trl_closed c1681trr_closed
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 10028705217
noncomputable def c1682tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320c34f0dfc340c100c03f00c043c1
noncomputable def c1682tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fc80f2f0c8f32fcc8cf2
noncomputable def c1682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1682tll c1682tlr
noncomputable def c1682trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03f8cfef3f8f3e30fbc3e0cfbf3e
noncomputable def c1682trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cffff80f30fccccf
noncomputable def c1682tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1682trl c1682trr
noncomputable def c1682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1682tl c1682tr
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1682t⟩
theorem c1682tll_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tll.values = true := by
  decide +kernel
theorem c1682tlr_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tlr.values = true := by
  decide +kernel
theorem c1682tl_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1682tll c1682tlr (by decide +kernel) c1682tll_closed c1682tlr_closed
theorem c1682trl_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682trl.values = true := by
  decide +kernel
theorem c1682trr_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682trr.values = true := by
  decide +kernel
theorem c1682tr_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1682trl c1682trr (by decide +kernel) c1682trl_closed c1682trr_closed
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1682tl c1682tr (by decide +kernel) c1682tl_closed c1682tr_closed
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 10028713217
noncomputable def c1683tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc34f0d0034c0df03430103043f000c00f000043c1
noncomputable def c1683tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc80f233cbcf20cc8f3200c8c32f0cbf32
noncomputable def c1683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1683tll c1683tlr
noncomputable def c1683trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffe33fbcfe0ff8f3efcfbc3e00f8c3e0cf80fe
noncomputable def c1683trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf303fc0f03cc3f3003c0cf
noncomputable def c1683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1683trl c1683trr
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1683t⟩
theorem c1683tll_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tll.values = true := by
  decide +kernel
theorem c1683tlr_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tlr.values = true := by
  decide +kernel
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1683tll c1683tlr (by decide +kernel) c1683tll_closed c1683tlr_closed
theorem c1683trl_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683trl.values = true := by
  decide +kernel
theorem c1683trr_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683trr.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1683trl c1683trr (by decide +kernel) c1683trl_closed c1683trr_closed
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 10028745217
noncomputable def c1684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc83f23fc8cf2f0c80f2f3cbf3d0cf4f3d03040300fc03010f04c32
noncomputable def c1684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c3f3033fccf3ffbcfe0ff80fe30fbc3e33fbffe
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1684t⟩
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tl.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tr.values = true := by
  decide +kernel
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 10028777217
noncomputable def c1685tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4f3dfcf40fd03043c100c03f00c0433d
noncomputable def c1685tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbf3203c8cf230cbc320ff4ffdfff4f32
noncomputable def c1685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1685tll c1685tlr
noncomputable def c1685trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8f3efcf80fe30fbc3e3fcbff200f833e
noncomputable def c1685trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf0fcc0cf0ff8ffefff8ccf
noncomputable def c1685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1685trl c1685trr
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1685t⟩
theorem c1685tll_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tll.values = true := by
  decide +kernel
theorem c1685tlr_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tlr.values = true := by
  decide +kernel
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1685tll c1685tlr (by decide +kernel) c1685tll_closed c1685tlr_closed
theorem c1685trl_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685trl.values = true := by
  decide +kernel
theorem c1685trr_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685trr.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1685trl c1685trr (by decide +kernel) c1685trl_closed c1685trr_closed
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 10028785217
noncomputable def c1686tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320cf4f3dfcf40c100c03f00c043c1
noncomputable def c1686tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc83f23fc8cf23ccbf3203cbcf2
noncomputable def c1686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1686tll c1686tlr
noncomputable def c1686trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03f8cfef3f8f3e30fbc3e0cfbf3e
noncomputable def c1686trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccffff83f3033fccf
noncomputable def c1686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1686trl c1686trr
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1686t⟩
theorem c1686tll_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tll.values = true := by
  decide +kernel
theorem c1686tlr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tlr.values = true := by
  decide +kernel
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1686tll c1686tlr (by decide +kernel) c1686tll_closed c1686tlr_closed
theorem c1686trl_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686trl.values = true := by
  decide +kernel
theorem c1686trr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686trr.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1686trl c1686trr (by decide +kernel) c1686trl_closed c1686trr_closed
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 10028793217
noncomputable def c1687tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320cf4f3dfcf40c100c03f00c043c1
noncomputable def c1687tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e0fc8ff2ffc8cf23ccbf3203cbcf2
noncomputable def c1687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1687tll c1687tlr
noncomputable def c1687trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33fbcfe0ffbf3ef0f833e3cf80fe
noncomputable def c1687trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf03cc3f3033fccf
noncomputable def c1687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1687trl c1687trr
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1687t⟩
theorem c1687tll_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tll.values = true := by
  decide +kernel
theorem c1687tlr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tlr.values = true := by
  decide +kernel
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1687tll c1687tlr (by decide +kernel) c1687tll_closed c1687tlr_closed
theorem c1687trl_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687trl.values = true := by
  decide +kernel
theorem c1687trr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687trr.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1687trl c1687trr (by decide +kernel) c1687trl_closed c1687trr_closed
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 10092649217
noncomputable def c1688tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f04c3c10030700c100f040301c0c0700f0000c000f0303c0c301
noncomputable def c1688tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330dccc34030dc0c34c30d33f043fc1ccf040fc1c3f073fc1
noncomputable def c1688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c1688tll c1688tlr
noncomputable def c1688trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f830fe3c0f800fec03f8003e0c0f800f23c0cbf032c03cb303e
noncomputable def c1688trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cf3c33c00cfc033c30cf00fcf03f300ffb03fe30ff8c3f3
noncomputable def c1688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c1688trl c1688trr
noncomputable def c1688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1688tl c1688tr
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1688t⟩
theorem c1688tll_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tll.values = true := by
  decide +kernel
theorem c1688tlr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tlr.values = true := by
  decide +kernel
theorem c1688tl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c1688tll c1688tlr (by decide +kernel) c1688tll_closed c1688tlr_closed
theorem c1688trl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688trl.values = true := by
  decide +kernel
theorem c1688trr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688trr.values = true := by
  decide +kernel
theorem c1688tr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c1688trl c1688trr (by decide +kernel) c1688trl_closed c1688trr_closed
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1688tl c1688tr (by decide +kernel) c1688tl_closed c1688tr_closed
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 10348641257
noncomputable def c1689t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c003e0330c3032000c0030c003040332
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1689t⟩
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689t.values = true := by
  decide +kernel
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 10348641337
noncomputable def c1690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0cf8ff200f80c33cc8c320cc830c00c000c0304cf2
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1690t⟩
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  decide +kernel
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 10348641457
noncomputable def c1691tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330323c0c833c10ff0430320030430c1000c0033c03cf03cc1
noncomputable def c1691tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c830f2cc3c8f0f203cc83f3200cc83332ccccb3f32
noncomputable def c1691tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1691tlll c1691tllr
noncomputable def c1691tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcbf3f20ffcb3ff20cfcb33f2cf3c8fcf2ff3c8f3f2
noncomputable def c1691tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf8c33e0ccfb333e3c0fbf03e000f8c03ecc0f8033e
noncomputable def c1691tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c1691tlrl c1691tlrr
noncomputable def c1691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1691tll c1691tlr
noncomputable def c1691trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f8c0fecc3f8f0fecfcf8ff3e03cf8cf3e0fcfbff3e
noncomputable def c1691trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffbf3fe33ffb3ffe30ffb33fecf3f8fcfeff3f8f3fe
noncomputable def c1691trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c1691trll c1691trlr
noncomputable def c1691trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ff0cf0333ccccf0c33f30cf0330c00cf3033cf0cf
noncomputable def c1691trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcffcf3c0fcf0cf3f33cf3cf3ccfcf
noncomputable def c1691trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50127) c1691trrl c1691trrr
noncomputable def c1691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c1691trl c1691trr
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcfcc3300), c1691t⟩
theorem c1691tlll_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tlll.values = true := by
  decide +kernel
theorem c1691tllr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tllr.values = true := by
  decide +kernel
theorem c1691tll_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1691tlll c1691tllr (by decide +kernel) c1691tlll_closed c1691tllr_closed
theorem c1691tlrl_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tlrl.values = true := by
  decide +kernel
theorem c1691tlrr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tlrr.values = true := by
  decide +kernel
theorem c1691tlr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c1691tlrl c1691tlrr (by decide +kernel) c1691tlrl_closed c1691tlrr_closed
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1691tll c1691tlr (by decide +kernel) c1691tll_closed c1691tlr_closed
theorem c1691trll_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trll.values = true := by
  decide +kernel
theorem c1691trlr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trlr.values = true := by
  decide +kernel
theorem c1691trl_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c1691trll c1691trlr (by decide +kernel) c1691trll_closed c1691trlr_closed
theorem c1691trrl_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trrl.values = true := by
  decide +kernel
theorem c1691trrr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trrr.values = true := by
  decide +kernel
theorem c1691trr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50127) c1691trrl c1691trrr (by decide +kernel) c1691trrl_closed c1691trrr_closed
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c1691trl c1691trr (by decide +kernel) c1691trl_closed c1691trr_closed
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 10348641537
noncomputable def c1692tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c83c130c833c00c00f000f00c1
noncomputable def c1692tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbff200fbcf23ccbf3233c8ff2
noncomputable def c1692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1692tll c1692tlr
noncomputable def c1692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf030c0cff33cffef3f83fe03f833e3cfbf3e33fbffe
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1692t⟩
theorem c1692tll_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tll.values = true := by
  decide +kernel
theorem c1692tlr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tlr.values = true := by
  decide +kernel
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1692tll c1692tlr (by decide +kernel) c1692tll_closed c1692tlr_closed
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tr.values = true := by
  decide +kernel
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 10412649217
noncomputable def c1693tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320f0400d0c343f000c033003c00c1
noncomputable def c1693tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8ff2ffc8cf20cc8f32fccbcf2
noncomputable def c1693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1693tll c1693tlr
noncomputable def c1693trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3fbf3ef0f833e3cf80fe
noncomputable def c1693trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccffff80c3033fccf
noncomputable def c1693tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1693trl c1693trr
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1693t⟩
theorem c1693tll_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tll.values = true := by
  decide +kernel
theorem c1693tlr_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tlr.values = true := by
  decide +kernel
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1693tll c1693tlr (by decide +kernel) c1693tll_closed c1693tlr_closed
theorem c1693trl_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693trl.values = true := by
  decide +kernel
theorem c1693trr_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693trr.values = true := by
  decide +kernel
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1693trl c1693trr (by decide +kernel) c1693trl_closed c1693trr_closed
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 10412689217
noncomputable def c1694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0cf8ff200f80c33cc8c320cc800d00c00c10c34cf2
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1694t⟩
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  decide +kernel
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 10412769217
noncomputable def c1695tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c833d30c83c100c00f0030403d
noncomputable def c1695tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbff200fbcf23ccbf3233c8ff2
noncomputable def c1695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1695tll c1695tlr
noncomputable def c1695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf030c0cff33cffef3f83fe03f833e3cfbf3e33fbffe
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1695t⟩
theorem c1695tll_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tll.values = true := by
  decide +kernel
theorem c1695tlr_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tlr.values = true := by
  decide +kernel
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1695tll c1695tlr (by decide +kernel) c1695tll_closed c1695tlr_closed
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tr.values = true := by
  decide +kernel
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 10668641217
noncomputable def c1696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c33e3fc803e030c3323cc80c100c033030c8cf2
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1696t⟩
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  decide +kernel
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 10988641257
noncomputable def c1697tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033230cc8303230307c0c100ccbf30c00307330c000c0330c3cc3300c1
noncomputable def c1697tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f00cfcf3ccfcf3ff3ccccf3f33cc0cf3000fb003ec33cc3cf3
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1697t⟩
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tl.values = true := by
  decide +kernel
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tr.values = true := by
  decide +kernel
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 10988641337
noncomputable def c1698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf03cc0cf00f8cf23fc833e0cc80c130c8c0c00c000c3c30f32
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1698t⟩
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  decide +kernel
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 10988641457
noncomputable def c1699tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330323c0c8f3c13ff04303200304f0c1000c0333c0fcf0fcc1
noncomputable def c1699tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c830f2cc3c8f0f203cc8ff3200cc8f332fcccbff32
noncomputable def c1699tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1699tlll c1699tllr
noncomputable def c1699tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff2fffcbf3f20ffcb3ff20cfcb33f2cf3c8fcf2ff3c8f3f2
noncomputable def c1699tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccf8333ecccf8f33efc0f8033ef00fb303e3c0fbc33e
noncomputable def c1699tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1699tlrl c1699tlrr
noncomputable def c1699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1699tll c1699tlr
noncomputable def c1699trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccfecf3fb30fe3c3fbf0fe3fcfbff3ef3cf83f3ecfcfbc0fe
noncomputable def c1699trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf3ffe3fffbfffe3cffbf3feff3fbc3feccffbcffe
noncomputable def c1699trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64766) c1699trll c1699trlr
noncomputable def c1699trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f3ccf3f33ffccf3c33ff0cff033c30cfcc33c3ccf
noncomputable def c1699trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcffcf3c0fcf0cf3f33cf3cf3fcfcf
noncomputable def c1699trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246735) c1699trrl c1699trrr
noncomputable def c1699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 207) c1699trl c1699trr
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcfcc3f00), c1699t⟩
theorem c1699tlll_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tlll.values = true := by
  decide +kernel
theorem c1699tllr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tllr.values = true := by
  decide +kernel
theorem c1699tll_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1699tlll c1699tllr (by decide +kernel) c1699tlll_closed c1699tllr_closed
theorem c1699tlrl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tlrl.values = true := by
  decide +kernel
theorem c1699tlrr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tlrr.values = true := by
  decide +kernel
theorem c1699tlr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1699tlrl c1699tlrr (by decide +kernel) c1699tlrl_closed c1699tlrr_closed
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1699tll c1699tlr (by decide +kernel) c1699tll_closed c1699tlr_closed
theorem c1699trll_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trll.values = true := by
  decide +kernel
theorem c1699trlr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trlr.values = true := by
  decide +kernel
theorem c1699trl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64766) c1699trll c1699trlr (by decide +kernel) c1699trll_closed c1699trlr_closed
theorem c1699trrl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trrl.values = true := by
  decide +kernel
theorem c1699trrr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trrr.values = true := by
  decide +kernel
theorem c1699trr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246735) c1699trrl c1699trrr (by decide +kernel) c1699trrl_closed c1699trrr_closed
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 207) c1699trl c1699trr (by decide +kernel) c1699trl_closed c1699trr_closed
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 10988641537
noncomputable def c1700tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80c10f04f3c00c03f030f00fc
noncomputable def c1700tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8ff2ffc8cf20cc8f32fccbcf2
noncomputable def c1700tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1700tll c1700tlr
noncomputable def c1700trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3fbf3ef0f833e3cf80fe
noncomputable def c1700trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccffff80f3033fccf
noncomputable def c1700tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1700trl c1700trr
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1700t⟩
theorem c1700tll_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tll.values = true := by
  decide +kernel
theorem c1700tlr_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tlr.values = true := by
  decide +kernel
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1700tll c1700tlr (by decide +kernel) c1700tll_closed c1700tlr_closed
theorem c1700trl_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700trl.values = true := by
  decide +kernel
theorem c1700trr_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700trr.values = true := by
  decide +kernel
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1700trl c1700trr (by decide +kernel) c1700trl_closed c1700trr_closed
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 11052649217
noncomputable def c1701tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff04c0d3307cc13f073f0030733000c3030c3c30c1
noncomputable def c1701tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2fcc8cf2f3c8332ccc8c323c37f0df0c8f32
noncomputable def c1701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1701tll c1701tlr
noncomputable def c1701trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8ffec3f8cfef3fb33e3cfbc3ec0f8c3e0cfbf3e
noncomputable def c1701trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33ccf303cf0f3f3ccccf
noncomputable def c1701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1701trl c1701trr
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1701t⟩
theorem c1701tll_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tll.values = true := by
  decide +kernel
theorem c1701tlr_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tlr.values = true := by
  decide +kernel
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1701tll c1701tlr (by decide +kernel) c1701tll_closed c1701tlr_closed
theorem c1701trl_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701trl.values = true := by
  decide +kernel
theorem c1701trr_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701trr.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1701trl c1701trr (by decide +kernel) c1701trl_closed c1701trr_closed
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 11308641217
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f803e30f8ff233cbcf2ffc8f32f0c83320f040300fc00c130cbf32
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c0f3033fccf3ffbcfe0ff80fe3cfbf3e33fbffe
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 11372641217
noncomputable def c1703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3e00f8c3e3fc8cf2f3cbff23ccbc320cc83c100c00c130cbf32
noncomputable def c1703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c0f3033fccf3ffbcfe0ff80fe3cfbf3e33fbffe
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1703t⟩
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tl.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tr.values = true := by
  decide +kernel
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 11692641217
noncomputable def c1704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc0c0cf30c8030030403e
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1704t⟩
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  decide +kernel
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 11948641217
noncomputable def c1705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c03e0cf83033cc8cf200c00c130c8ff2
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1705t⟩
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  decide +kernel
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 12268689217
noncomputable def c1706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ccc0cf00f8cf23fc833e30c80c10f34cf000c03303fc0f32
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1706t⟩
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  decide +kernel
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 12268769217
noncomputable def c1707tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd30c80c10f040fd33c03f000c0c303cc0ff0
noncomputable def c1707tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf803e30fbc3ef3c8ff23ccbf3233cbff2
noncomputable def c1707tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1707tll c1707tlr
noncomputable def c1707trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffe00cc333f3f83fefcf80fe33f8ffe
noncomputable def c1707trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcffc3c0cff03c30f3c3cccf
noncomputable def c1707tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c1707trl c1707trr
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1707t⟩
theorem c1707tll_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tll.values = true := by
  decide +kernel
theorem c1707tlr_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tlr.values = true := by
  decide +kernel
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1707tll c1707tlr (by decide +kernel) c1707tll_closed c1707tlr_closed
theorem c1707trl_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707trl.values = true := by
  decide +kernel
theorem c1707trr_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707trr.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c1707trl c1707trr (by decide +kernel) c1707trl_closed c1707trr_closed
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 12332641217
noncomputable def c1708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf3ccc333cccff3300fbcc130cb0c100c00c1330703e
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1708t⟩
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  decide +kernel
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 12588641217
noncomputable def c1709tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f0c8f32fcc83c100c00f00304c32
noncomputable def c1709tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf8c3e3fcbff200fbc3e
noncomputable def c1709tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1709tll c1709tlr
noncomputable def c1709trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ccc00f303fffef3f83fe3ff8033
noncomputable def c1709trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf3c3ff0f033fccf
noncomputable def c1709tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 783) c1709trl c1709trr
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1709t⟩
theorem c1709tll_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tll.values = true := by
  decide +kernel
theorem c1709tlr_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tlr.values = true := by
  decide +kernel
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1709tll c1709tlr (by decide +kernel) c1709tll_closed c1709tlr_closed
theorem c1709trl_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709trl.values = true := by
  decide +kernel
theorem c1709trr_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709trr.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 783) c1709trl c1709trr (by decide +kernel) c1709trl_closed c1709trr_closed
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 12652641217
noncomputable def c1710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c03e0cf83333cc8cf200c00c130c8ff2
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1710t⟩
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  decide +kernel
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 14636641257
noncomputable def c1711tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cb00c130304c001000c0300c0cc3000c1
noncomputable def c1711tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33ff00ff033fcc0c30ccc8003ec00f800ff
noncomputable def c1711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1711tl c1711tr
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c1711t⟩
theorem c1711tl_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711tl.values = true := by
  decide +kernel
theorem c1711tr_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711tr.values = true := by
  decide +kernel
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1711tl c1711tr (by decide +kernel) c1711tl_closed c1711tr_closed
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 15212641257
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc100c83c1cf04fc1c0040c100c0c0cf0330c1
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff0f303ff0ff03fb0fef0c803e30f80f3
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 15148641277
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230cbfcc03070c10f333cc00c0c0cf030fcc
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccffc3f8cf300f8c3e03fbcf3
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 14636641297
noncomputable def c1714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00fb00303040303030c32
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1714t⟩
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  decide +kernel
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 14124689397
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc0304c0c3c30ccc3cc0cf000c0c300cc0ff0
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc33e00fc33f33c8ff20f34c323cc803e
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 14124769397
noncomputable def c1716tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4c80005c04bf200017012f4817793c011375de4f12f4dd7793c012a00020712fa800081c000000006000000177690000175dda40044817793c
noncomputable def c1716tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x897800bbe57a5e002ef94897aeebbd57a5ebbaef54002000bbe50000000c8040002eed2014bea05dd72004add775c84beb75dd7200022eebbd5
noncomputable def c1716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19999978952) c1716tll c1716tlr
noncomputable def c1716trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25d774b60112002df78897dd774ae7a5f75dd2b800201774b67a5e00012b889781774ae4bd20000e08002000048e225e00012b9e9781774ae
noncomputable def c1716trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8978010cd77a5e004335c897aef2aa77a5ebbcaa9c0020010cd7225e001ea9de978007aa70112bbadf792f4aeeb7de0008001ea9c0022ef2aa7
noncomputable def c1716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302583097310) c1716trl c1716trr
noncomputable def c1716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387829634) c1716tl c1716tr
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5d7702eebbac0058000), (unpackWindows 6 3 5 0x1e97912f4bd202240020000), c1716t⟩
theorem c1716tll_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716tll.values = true := by
  decide +kernel
theorem c1716tlr_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716tlr.values = true := by
  decide +kernel
theorem c1716tl_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19999978952) c1716tll c1716tlr (by decide +kernel) c1716tll_closed c1716tlr_closed
theorem c1716trl_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716trl.values = true := by
  decide +kernel
theorem c1716trr_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716trr.values = true := by
  decide +kernel
theorem c1716tr_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302583097310) c1716trl c1716trr (by decide +kernel) c1716trl_closed c1716trr_closed
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387829634) c1716tl c1716tr (by decide +kernel) c1716tl_closed c1716tr_closed
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 14124705437
noncomputable def c1717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80c13337ccdf0f0cfc00c3c3030f3cfc
noncomputable def c1717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03fc3ff3ffcf3ef3c803e0cfbf3e
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1717t⟩
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tl.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tr.values = true := by
  decide +kernel
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 14124785437
noncomputable def c1718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30cbc3c00c3c3030f00c1
noncomputable def c1718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff80ff33fc3fef0f8cfef3f8ffe
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1718t⟩
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tl.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tr.values = true := by
  decide +kernel
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 14124793437
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff00fbcfd30c80ff0304cfcf3f0c3c00c3c30f0f0cfd
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 14508641457
noncomputable def c1720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1fcf3c01030733c00c0c3c0cf0f3c
noncomputable def c1720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff330fcc303fc03ef30703230cb03e
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1720t⟩
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tl.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tr.values = true := by
  decide +kernel
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 15276641457
noncomputable def c1721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8c32f0c803ef0040c100c0c3cf0f3032
noncomputable def c1721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3cc0ff33ffffef3f83fe3ff8cf3
noncomputable def c1721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1721tl c1721tr
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1721t⟩
theorem c1721tl_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tl.values = true := by
  decide +kernel
theorem c1721tr_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tr.values = true := by
  decide +kernel
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1721tl c1721tr (by decide +kernel) c1721tl_closed c1721tr_closed
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 14124641537
noncomputable def c1722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c130cbffc0ff0ffc03040fc33f0c3c00c03f0f0f3cfc
noncomputable def c1722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffe03fccfef3fbc3e00f8c3e03f83fe
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1722t⟩
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tl.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tr.values = true := by
  decide +kernel
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 15788657217
noncomputable def c1723tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04001c004f3000c0330ccc3f30
noncomputable def c1723tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0373c10037cc103070c133043c1
noncomputable def c1723tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1723tlll c1723tllr
noncomputable def c1723tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c803230c8fcd0f373cdff34ccd03370cd3c37c0d0c3730dfc37ccd
noncomputable def c1723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1723tll c1723tlr
noncomputable def c1723trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc83f23fc8cf23ccbf3203cbcf2
noncomputable def c1723trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcf833ec0f8c3ef0fb33e
noncomputable def c1723trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1723trll c1723trlr
noncomputable def c1723trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fff3c3c30c3c3fffbcfe0ff8ffe030c0ff
noncomputable def c1723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1723trl c1723trr
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1723t⟩
theorem c1723tlll_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlll.values = true := by
  decide +kernel
theorem c1723tllr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tllr.values = true := by
  decide +kernel
theorem c1723tll_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1723tlll c1723tllr (by decide +kernel) c1723tlll_closed c1723tllr_closed
theorem c1723tlr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlr.values = true := by
  decide +kernel
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1723tll c1723tlr (by decide +kernel) c1723tll_closed c1723tlr_closed
theorem c1723trll_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trll.values = true := by
  decide +kernel
theorem c1723trlr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trlr.values = true := by
  decide +kernel
theorem c1723trl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1723trll c1723trlr (by decide +kernel) c1723trll_closed c1723trlr_closed
theorem c1723trr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trr.values = true := by
  decide +kernel
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1723trl c1723trr (by decide +kernel) c1723trl_closed c1723trr_closed
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 16428657217
noncomputable def c1724tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0700103070c13fc3ff000c03f0cfc0001
noncomputable def c1724tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f370cd0f373cd3037c0d3f07fc100340cd
noncomputable def c1724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1724tll c1724tlr
noncomputable def c1724trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f80fec3f8cfe00f8c3e00c8c32f0cbc3e
noncomputable def c1724trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fc0f3cff8ffefffb0f3
noncomputable def c1724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1724trl c1724trr
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1724t⟩
theorem c1724tll_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tll.values = true := by
  decide +kernel
theorem c1724tlr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tlr.values = true := by
  decide +kernel
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1724tll c1724tlr (by decide +kernel) c1724tll_closed c1724tlr_closed
theorem c1724trl_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724trl.values = true := by
  decide +kernel
theorem c1724trr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724trr.values = true := by
  decide +kernel
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1724trl c1724trr (by decide +kernel) c1724trl_closed c1724trr_closed
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 16428673217
noncomputable def c1725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c803ec0ccc0d00c0cf003043cd
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1725t⟩
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  decide +kernel
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 15788697217
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd303430d3c340c100c0330000400d
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0cf80c303fccf230c83323cc803e
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 16428697217
noncomputable def c1727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c803ef03403230c83c1003400100c03f00304c0d
noncomputable def c1727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe03cc0fff3f83fef0f80fe33f8ffe
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1727t⟩
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tl.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tr.values = true := by
  decide +kernel
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 18092689217
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323307cc100340c100c3030c0070c1
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fc0c300fb03ef00f0c3
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 18092769217
noncomputable def c1729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3230cbfc1cf04fc100f40c1c3070f000c00f0c0043c1
noncomputable def c1729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc0ff30ffc3fc3ffc03030c0fe00f8c3ec3fb0c3
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1729t⟩
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tl.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tr.values = true := by
  decide +kernel
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 18348641277
noncomputable def c1730tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323c33f0c0307c0c00c0330303030c
noncomputable def c1730tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfcb0f2ccc8f3203c8cf2
noncomputable def c1730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1730tll c1730tlr
noncomputable def c1730trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f0cfc3ff0ccc30cfbc03fc0fcc3
noncomputable def c1730trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c1730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1730trl c1730trr
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1730t⟩
theorem c1730tll_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tll.values = true := by
  decide +kernel
theorem c1730tlr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tlr.values = true := by
  decide +kernel
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1730tll c1730tlr (by decide +kernel) c1730tll_closed c1730tlr_closed
theorem c1730trl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730trl.values = true := by
  decide +kernel
theorem c1730trr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730trr.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1730trl c1730trr (by decide +kernel) c1730trl_closed c1730trr_closed
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 18348641337
noncomputable def c1731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00fbc0330fc0c100c000c3030c32
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1731t⟩
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  decide +kernel
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 18348641377
noncomputable def c1732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3200c0c0c030403e
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1732t⟩
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  decide +kernel
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 18348641397
noncomputable def c1733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff300fc0300fcc3200f8c0c00c000c0304003
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1733t⟩
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  decide +kernel
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 18348641457
noncomputable def c1734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13307f3cf0040c10cf333c00c0c3cf0f0f3c
noncomputable def c1734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffcc330fc0ffc0fbc03c0c8c3200f8cc3
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1734t⟩
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tl.values = true := by
  decide +kernel
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tr.values = true := by
  decide +kernel
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 18348641537
noncomputable def c1735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc320304ffcfff03c1f3f00fc33f0c3c00c03f0f0f03fc
noncomputable def c1735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc0330fc0ff3ffbcfe0ff80fe30fbc3e33fbffe
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1735t⟩
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tl.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tr.values = true := by
  decide +kernel
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 18348641577
noncomputable def c1736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef0c803e30f80c100c0c3cf0f0c32
noncomputable def c1736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f33fbcfef00fc3f
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1736t⟩
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tl.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tr.values = true := by
  decide +kernel
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 18348641597
noncomputable def c1737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3200c0c3c030403e
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1737t⟩
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  decide +kernel
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 18668705217
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8cf2f3c803e3337ccd00c3c300304c32
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffcfbc3330fccff
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 18668777217
noncomputable def c1739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30f8c323ff7ffdf0c8cfdf3f40c100c3c300f043fd
noncomputable def c1739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03fcffefffbcfe03f8cfe0ffbc33
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1739t⟩
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tl.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tr.values = true := by
  decide +kernel
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 18668785217
noncomputable def c1740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbc3200fbc3e33f7cfd00c3c300304c32
noncomputable def c1740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33ffc330ff8ffefff8c3f
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1740t⟩
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tl.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tr.values = true := by
  decide +kernel
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 18668793217
noncomputable def c1741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3ffc3330c803e33f4030f0c00c1f3f4c3f
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1741t⟩
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  decide +kernel
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 18988641337
noncomputable def c1742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc8f3233c80c13f33fcc30c8ccc3c33f0cf0300300030c0c0c33ccc
noncomputable def c1742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0ffff330fff330cfbc33f3ccf3f
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1742t⟩
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tl.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tr.values = true := by
  decide +kernel
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 18988641377
noncomputable def c1743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbcf200f833e0304c3200c0cccf330cf2
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1743t⟩
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tl.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 18988641397
noncomputable def c1744tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbfcc03043c1f3303cc00c00f03330fcc
noncomputable def c1744tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcf8c3ef0f833e3fcbff2fcc8cf2f3c803e
noncomputable def c1744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1744tll c1744tlr
noncomputable def c1744trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf33fcc333fccccf33ffbffe33fbcfe0ffbc33
noncomputable def c1744trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f30ffc3f0cfc0ff
noncomputable def c1744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1744trl c1744trr
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1744t⟩
theorem c1744tll_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tll.values = true := by
  decide +kernel
theorem c1744tlr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tlr.values = true := by
  decide +kernel
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1744tll c1744tlr (by decide +kernel) c1744tll_closed c1744tlr_closed
theorem c1744trl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744trl.values = true := by
  decide +kernel
theorem c1744trr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744trr.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1744trl c1744trr (by decide +kernel) c1744trl_closed c1744trr_closed
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
