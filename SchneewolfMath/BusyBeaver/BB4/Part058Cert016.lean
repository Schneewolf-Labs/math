import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c1822M : Machine 4 := unpackMachine4 22990709207
noncomputable def c1822tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2f73e633bb90000000053bb9000003e633bb9000173e633bb90000002f312810000000000100000a90000010000000000022810000500002aa5
noncomputable def c1822tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x5ef70001bbf1bdef701f316dd000b70001bbf1002f701f316ddbdef73e633bb90000501f316dd0001701f316dd05ef701f316dd
noncomputable def c1822tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 104415996623801) c1822tlll c1822tllr
noncomputable def c1822tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x50000048a002f701f3fbf105ef701f3fbf1bdef701f3fbf1000050017bbf1002f7000fbbf105ef7000fbbf1bdef7000fbbf10001701f3fbf1
noncomputable def c1822tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3e62d75e05ef701f31e4ebdef701f31e4e0001701f31e4e00000000557160000500179e460001700002e4e002f701f31e4e
noncomputable def c1822tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1046664982) c1822tlrl c1822tlrr
noncomputable def c1822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3341377182219249) c1822tll c1822tlr
noncomputable def c1822trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2f7000f9e7e05ef700007e6ebdef700007e6e000b70000be6e016f700000e6e002f73e62d75e05ef73e62d75ebdef73e62d75ebdef700000e6e
noncomputable def c1822trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2ee01f319b7016fc00000daf0000e01f319b7002fc0000058bbdef7000f9e7e2defc00000383bdefc00000383bdefc00000d9f
noncomputable def c1822trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 104414950956670) c1822trll c1822trlr
noncomputable def c1822trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x5ef7000f98df000b7000f98df002f7000f98dfbdefc000f9fc7bdeee01f319b7002fc000f9fc705efc000f9fc70000e000029d7
noncomputable def c1822trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x170000bcf305ef700007cf3bdef700007cf3000bc0000bde700000001798df05efc00007de7bdefc00007de7016f700007cf3
noncomputable def c1822trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3341377183127775) c1822trrl c1822trrr
noncomputable def c1822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 104376327936439) c1822trl c1822trr
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 99830912862) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x179000f901f310000b000070000200000), (unpackWindows 8 4 5 0xbdef705ef7016f7002f7000b7000170000500000), c1822t⟩
theorem c1822tlll_closed : every (GhostNGram.checkLocal c1822M c1822S 3) c1822tlll.values = true := by
  decide +kernel
theorem c1822tllr_closed : every (GhostNGram.checkLocal c1822M c1822S 3) c1822tllr.values = true := by
  decide +kernel
theorem c1822tll_closed : every (GhostNGram.checkLocal c1822M c1822S 3) c1822tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 104415996623801) c1822tlll c1822tllr (by decide +kernel) c1822tlll_closed c1822tllr_closed
theorem c1822tlrl_closed : every (GhostNGram.checkLocal c1822M c1822S 3) c1822tlrl.values = true := by
  decide +kernel
theorem c1822tlrr_closed : every (GhostNGram.checkLocal c1822M c1822S 3) c1822tlrr.values = true := by
  decide +kernel
theorem c1822tlr_closed : every (GhostNGram.checkLocal c1822M c1822S 3) c1822tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1046664982) c1822tlrl c1822tlrr (by decide +kernel) c1822tlrl_closed c1822tlrr_closed
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 3) c1822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3341377182219249) c1822tll c1822tlr (by decide +kernel) c1822tll_closed c1822tlr_closed
theorem c1822trll_closed : every (GhostNGram.checkLocal c1822M c1822S 3) c1822trll.values = true := by
  decide +kernel
theorem c1822trlr_closed : every (GhostNGram.checkLocal c1822M c1822S 3) c1822trlr.values = true := by
  decide +kernel
theorem c1822trl_closed : every (GhostNGram.checkLocal c1822M c1822S 3) c1822trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 104414950956670) c1822trll c1822trlr (by decide +kernel) c1822trll_closed c1822trlr_closed
theorem c1822trrl_closed : every (GhostNGram.checkLocal c1822M c1822S 3) c1822trrl.values = true := by
  decide +kernel
theorem c1822trrr_closed : every (GhostNGram.checkLocal c1822M c1822S 3) c1822trrr.values = true := by
  decide +kernel
theorem c1822trr_closed : every (GhostNGram.checkLocal c1822M c1822S 3) c1822trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3341377183127775) c1822trrl c1822trrr (by decide +kernel) c1822trrl_closed c1822trrr_closed
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 3) c1822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 104376327936439) c1822trl c1822trr (by decide +kernel) c1822trl_closed c1822trr_closed
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 3) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 99830912862) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 24590709207
noncomputable def c1823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce030cc3d0003c0000c4c32
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1823t⟩
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  decide +kernel
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 24718709207
noncomputable def c1824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0338c323cc80c330f7cc000c43000003c00fc00f3d
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1824t⟩
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  decide +kernel
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 24910709207
noncomputable def c1825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f000cf3203383033cf403130f7f000003c00f300c32
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1825t⟩
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  decide +kernel
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 25102709207
noncomputable def c1826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce03ccc3d0003c0000c4c32
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1826t⟩
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  decide +kernel
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 25166709207
noncomputable def c1827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f300ff033033b0ce03ccc3d30c80310003c00c0c4c0e
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1827t⟩
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  decide +kernel
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 25230709207
noncomputable def c1828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc03f30fccff03ccc3203380310003c0030f43f3
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1828t⟩
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  decide +kernel
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 25550709207
noncomputable def c1829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03380f30fccc3d0003c0000c4c32
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1829t⟩
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  decide +kernel
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 21109207
noncomputable def c1830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf320338c3d3cf4c32fc03cc00003c000c00031
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1830t⟩
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  decide +kernel
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 88309287
noncomputable def c1831tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3000c3033c0cfc000c00003c000c03cc0
noncomputable def c1831tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d3cc7f3130f4331fc30031c0c7331
noncomputable def c1831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1831tll c1831tlr
noncomputable def c1831trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233c8c32ccf4f3dfcf4f32
noncomputable def c1831trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c30c0f303030c003c338ccef33b003
noncomputable def c1831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1831trl c1831trr
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1831t⟩
theorem c1831tll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tll.values = true := by
  decide +kernel
theorem c1831tlr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlr.values = true := by
  decide +kernel
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1831tll c1831tlr (by decide +kernel) c1831tll_closed c1831tlr_closed
theorem c1831trl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trl.values = true := by
  decide +kernel
theorem c1831trr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trr.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1831trl c1831trr (by decide +kernel) c1831trl_closed c1831trr_closed
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 152309287
noncomputable def c1832tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f030f0cfc33cc00003c00fc00c0c
noncomputable def c1832tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d00f703d30f7f310cc73313cc40f1
noncomputable def c1832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1832tll c1832tlr
noncomputable def c1832trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233c8c32ccf4f3dfcf4f32
noncomputable def c1832trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003cc0ccce3c380cec33bcce
noncomputable def c1832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1832trl c1832trr
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1832t⟩
theorem c1832tll_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tll.values = true := by
  decide +kernel
theorem c1832tlr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tlr.values = true := by
  decide +kernel
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1832tll c1832tlr (by decide +kernel) c1832tll_closed c1832tlr_closed
theorem c1832trl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832trl.values = true := by
  decide +kernel
theorem c1832trr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832trr.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1832trl c1832trr (by decide +kernel) c1832trl_closed c1832trr_closed
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 216309287
noncomputable def c1833tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33cc03033c0c3c03f000000c00f000cc0
noncomputable def c1833tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f403dc0f4c3dccc4f3100c70310cc7f31
noncomputable def c1833tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1833tll c1833tlr
noncomputable def c1833trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8f3203cb0f200c8c32ccf4f3dfcf4332
noncomputable def c1833trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3f33b003cc0f0ce003830e0338cce
noncomputable def c1833tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1833trl c1833trr
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1833t⟩
theorem c1833tll_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tll.values = true := by
  decide +kernel
theorem c1833tlr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tlr.values = true := by
  decide +kernel
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1833tll c1833tlr (by decide +kernel) c1833tll_closed c1833tlr_closed
theorem c1833trl_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833trl.values = true := by
  decide +kernel
theorem c1833trr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833trr.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1833trl c1833trr (by decide +kernel) c1833trl_closed c1833trr_closed
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 280309287
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf331fccc40331c0cc7c331fc030003100000f0003c0330031
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30003f000f00cef03380003cc3cbf0f2cc0f430320c3c800ce
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 408309287
noncomputable def c1835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf4c3d00c4f0cfc303313033f00f303c000000c003c03c0c
noncomputable def c1835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30fcce0338ccec00cf3203cbf3d0cf4f3d30c8cf2
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1835t⟩
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tl.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tr.values = true := by
  decide +kernel
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 472309287
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f7f3130f433130c7c313cc7f0cf030f0cf300000f003f003030031
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00f303333bcf2033bcce03c8f32fcc8c323cf7f3df0c8cf2
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 536309287
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d0cf4331fc3003130f4c0cf033f000003c00f300f0c
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30fcce0338ccec00ff3203cbc32fcf4c323cc8cf2
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 728309287
noncomputable def c1838tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0c3303cc03030f000000c00f003f00
noncomputable def c1838tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3cc7f3100f4331fc30031c0c7331
noncomputable def c1838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1838tll c1838tlr
noncomputable def c1838trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f230c8f3203c8f3df0f433dccf7f3d
noncomputable def c1838trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf033ccccccef3c80cec33bcce
noncomputable def c1838tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1838trl c1838trr
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1838t⟩
theorem c1838tll_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tll.values = true := by
  decide +kernel
theorem c1838tlr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tlr.values = true := by
  decide +kernel
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1838tll c1838tlr (by decide +kernel) c1838tll_closed c1838tlr_closed
theorem c1838trl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838trl.values = true := by
  decide +kernel
theorem c1838trr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838trr.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1838trl c1838trr (by decide +kernel) c1838trl_closed c1838trr_closed
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 792309287
noncomputable def c1839tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f030f0cfc33cc00003c00fc00c0c
noncomputable def c1839tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d33c4c3df0f4f3130c4331ccc7f31
noncomputable def c1839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1839tll c1839tlr
noncomputable def c1839trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2fcc80f2c3cbc323cf7f3d30c8f32
noncomputable def c1839trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f33b033cccf0cef03bf0e0338cce
noncomputable def c1839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1839trl c1839trr
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1839t⟩
theorem c1839tll_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tll.values = true := by
  decide +kernel
theorem c1839tlr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tlr.values = true := by
  decide +kernel
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1839tll c1839tlr (by decide +kernel) c1839tll_closed c1839tlr_closed
theorem c1839trl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839trl.values = true := by
  decide +kernel
theorem c1839trr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839trr.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1839trl c1839trr (by decide +kernel) c1839trl_closed c1839trr_closed
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 856309287
noncomputable def c1840tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f030f0cfc33cc00003c00fc00c0c
noncomputable def c1840tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f703d30f7f310cc73313cc403d
noncomputable def c1840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1840tll c1840tlr
noncomputable def c1840trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233c8c32ccf4f3dfcf4f32
noncomputable def c1840trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf033cccccce3c380cec33bcce
noncomputable def c1840tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1840trl c1840trr
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1840t⟩
theorem c1840tll_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tll.values = true := by
  decide +kernel
theorem c1840tlr_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tlr.values = true := by
  decide +kernel
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1840tll c1840tlr (by decide +kernel) c1840tll_closed c1840tlr_closed
theorem c1840trl_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840trl.values = true := by
  decide +kernel
theorem c1840trr_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840trr.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1840trl c1840trr (by decide +kernel) c1840trl_closed c1840trr_closed
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 920309287
noncomputable def c1841tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303d00cc4f331fccc7f00c00000f0003c0300031
noncomputable def c1841tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f033f00cf30333c0cc00ce0c0c830f2fc3cbc0ce
noncomputable def c1841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1841tl c1841tr
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1841t⟩
theorem c1841tl_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tl.values = true := by
  decide +kernel
theorem c1841tr_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tr.values = true := by
  decide +kernel
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1841tl c1841tr (by decide +kernel) c1841tl_closed c1841tr_closed
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 1048309287
noncomputable def c1842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3310c0f4f30c3fc3000313cf00ffc000000f0003c300f00c
noncomputable def c1842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f3f3fcfc033f03cfccf30f3c800ce0fcf430320c3c80cce
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1842t⟩
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tl.values = true := by
  decide +kernel
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tr.values = true := by
  decide +kernel
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 1112309287
noncomputable def c1843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d3fc7ff133c40310cc7cf13c30c0cf033f000003c00f303f0c
noncomputable def c1843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cf333333bf0e033bcce33c8f3203cbf3d0cf4f3d30cbc0e
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1843t⟩
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tl.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tr.values = true := by
  decide +kernel
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 1176309287
noncomputable def c1844t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcef00ccf0f20c0c830f2fc3c8003100cc4f00c00000f000fc030303d
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1844t⟩
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844t.values = true := by
  decide +kernel
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 88309487
noncomputable def c1845tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3cccf3cc0c0f0c3ccc03f000003000f0030c0
noncomputable def c1845tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f73313cc7f3130c7c31fcf0031c0c4331
noncomputable def c1845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1845tll c1845tlr
noncomputable def c1845trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233c8f32fcc80f2fcf4c320cf733d3cf7c32
noncomputable def c1845trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc3f338c03033b0ce333bc03
noncomputable def c1845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1845trl c1845trr
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1845t⟩
theorem c1845tll_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tll.values = true := by
  decide +kernel
theorem c1845tlr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tlr.values = true := by
  decide +kernel
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1845tll c1845tlr (by decide +kernel) c1845tll_closed c1845tlr_closed
theorem c1845trl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845trl.values = true := by
  decide +kernel
theorem c1845trr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845trr.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1845trl c1845trr (by decide +kernel) c1845trl_closed c1845trr_closed
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 152309487
noncomputable def c1846tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f0f0f3cfcf3cc00003c00fc00c3c
noncomputable def c1846tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d00f703d30f7f310cc73313cc70f1
noncomputable def c1846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1846tll c1846tlr
noncomputable def c1846trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233c8c32ccf4f3dfcf4f32
noncomputable def c1846trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0ccce3c380cec33bcce
noncomputable def c1846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1846trl c1846trr
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1846t⟩
theorem c1846tll_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tll.values = true := by
  decide +kernel
theorem c1846tlr_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tlr.values = true := by
  decide +kernel
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1846tll c1846tlr (by decide +kernel) c1846tll_closed c1846tlr_closed
theorem c1846trl_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846trl.values = true := by
  decide +kernel
theorem c1846trr_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846trr.values = true := by
  decide +kernel
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1846trl c1846trr (by decide +kernel) c1846trl_closed c1846trr_closed
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 216309487
noncomputable def c1847tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3cc030f3c3c3c03f000000c00f000cc0
noncomputable def c1847tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7f3100f703d0cc7331c0c4c31f0c4f31
noncomputable def c1847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1847tll c1847tlr
noncomputable def c1847trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb3323ccbf32c0c8c32ccf4f3dfcf7c32
noncomputable def c1847trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fccef00ff03033b0cef3cb00ecc38cce
noncomputable def c1847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1847trl c1847trr
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1847t⟩
theorem c1847tll_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847tll.values = true := by
  decide +kernel
theorem c1847tlr_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847tlr.values = true := by
  decide +kernel
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1847tll c1847tlr (by decide +kernel) c1847tll_closed c1847tlr_closed
theorem c1847trl_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847trl.values = true := by
  decide +kernel
theorem c1847trr_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847trr.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1847trl c1847trr (by decide +kernel) c1847trl_closed c1847trr_closed
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 280309487
noncomputable def c1848tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc4303dc0cc7c3313ccc40031c00c4f03c00000f000fc0f00331
noncomputable def c1848tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c003fc00fc0ce0000f0003fc3c800ce0c0c830f2cc3cb00ce
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1848t⟩
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tl.values = true := by
  decide +kernel
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tr.values = true := by
  decide +kernel
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 408309487
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfcf00310cc4c3cf0f3f000003c00f300f3c
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc3333bccef00c0f233c8c323cf7f3d3cc80ce
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 472309487
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfcf00310cc4c3cf0f3f000003c00f300f3c
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc3333bccef00c0f233c8c323cf7f3d3cc80ce
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 536309487
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3df0f433d00f40310cc4c3d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc3f3380ce333bc033c38c0ef0380f230c8f3233cbf0e
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 728309487
noncomputable def c1852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfcf00310cc4c3cf0f3f000003c00f300f3c
noncomputable def c1852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccfcf3333bccef0cc0f233c8c323cf7f3d3cc80ce
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1852t⟩
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tl.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tr.values = true := by
  decide +kernel
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 792309487
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf4c3df0f7f31f0c4331f3c7f3cf0f0f3cf300000f003f0030f0031
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc33fcccccefc380cef33bcf203c8cf23ccbf3d30cbc32fccbc0e
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 856309487
noncomputable def c1854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3d0cf4f3d30f40310cc7c3d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c1854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccfcf3f3380ce333bc33f038cf2f3cbf32f0c8f3203cbf0e
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1854t⟩
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tl.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tr.values = true := by
  decide +kernel
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 920309487
noncomputable def c1855t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cc30320c3c800ce000c4033100000f0003c0f0303d
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1855t⟩
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855t.values = true := by
  decide +kernel
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 1176309487
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3d0c0c803310c0f4333d3ccf0ff3c00000f0003c0f00031
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fffcff033fc3cffcf303338f3ce0f3c800ce3c338ffce
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 91509287
noncomputable def c1857tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30f0c3033cc00033c0c0300f00fc03c000000c000c00cc0
noncomputable def c1857tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3d00cb33df0f433d3cf403dc0f433100c7031ccc4c3d
noncomputable def c1857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1857tll c1857tlr
noncomputable def c1857trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc0e0038cf2f3cb00e03c8f32fcc833230cbc32cccb0f2
noncomputable def c1857trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30c303000f003cc0f0ce333bf0ecc38f0e033bcce
noncomputable def c1857tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1857trl c1857trr
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1857t⟩
theorem c1857tll_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tll.values = true := by
  decide +kernel
theorem c1857tlr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tlr.values = true := by
  decide +kernel
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1857tll c1857tlr (by decide +kernel) c1857tll_closed c1857tlr_closed
theorem c1857trl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857trl.values = true := by
  decide +kernel
theorem c1857trr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857trr.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1857trl c1857trr (by decide +kernel) c1857trl_closed c1857trr_closed
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 155509287
noncomputable def c1858tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c1858tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032ccf4f3dfcf4c3df0f403d0cc40f1c0f433d
noncomputable def c1858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1858tll c1858tlr
noncomputable def c1858trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0e33cbcf2003bf3203cb332f0c83323ccb0f2
noncomputable def c1858trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cccef33b003fc380ce0c3b30e3c3b0ce
noncomputable def c1858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1858trl c1858trr
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1858t⟩
theorem c1858tll_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tll.values = true := by
  decide +kernel
theorem c1858tlr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tlr.values = true := by
  decide +kernel
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1858tll c1858tlr (by decide +kernel) c1858tll_closed c1858tlr_closed
theorem c1858trl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858trl.values = true := by
  decide +kernel
theorem c1858trr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858trr.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1858trl c1858trr (by decide +kernel) c1858trl_closed c1858trr_closed
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 219509287
noncomputable def c1859tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c1859tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8f3dfcf4032f0f433d00f703d30f733d
noncomputable def c1859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1859tll c1859tlr
noncomputable def c1859trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e3038cf2f3c800efcc80f20ccb3323ccb0f2
noncomputable def c1859trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cccef33b003fc380ce0c3b30e3c3b0ce
noncomputable def c1859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1859trl c1859trr
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1859t⟩
theorem c1859tll_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tll.values = true := by
  decide +kernel
theorem c1859tlr_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tlr.values = true := by
  decide +kernel
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1859tll c1859tlr (by decide +kernel) c1859tll_closed c1859tlr_closed
theorem c1859trl_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859trl.values = true := by
  decide +kernel
theorem c1859trr_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859trr.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1859trl c1859trr (by decide +kernel) c1859trl_closed c1859trr_closed
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 411509287
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3100f7cc03030f0c3c03f000000c00f000cc0
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c0cec00f3030cc8f320cf4f3d30c80f2
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 475509287
noncomputable def c1861tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33cc03033c0c3c03f000000c00f000cc0
noncomputable def c1861tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d3cc7f3100c4c31f0c403d
noncomputable def c1861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1861tll c1861tlr
noncomputable def c1861trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380f2f3c800e0cc8f3200c8c32f0cbf32
noncomputable def c1861trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3f33b003cc0c0ce0c38f0efc38cce
noncomputable def c1861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1861trl c1861trr
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1861t⟩
theorem c1861tll_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tll.values = true := by
  decide +kernel
theorem c1861tlr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tlr.values = true := by
  decide +kernel
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1861tll c1861tlr (by decide +kernel) c1861tll_closed c1861tlr_closed
theorem c1861trl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861trl.values = true := by
  decide +kernel
theorem c1861trr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861trr.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1861trl c1861trr (by decide +kernel) c1861trl_closed c1861trr_closed
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 539509287
noncomputable def c1862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3030f0c00c4cc00003c00fc03cc0
noncomputable def c1862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3033b003cc0cf323cf4c320cc80f2
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1862t⟩
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tl.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tr.values = true := by
  decide +kernel
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 731509287
noncomputable def c1863tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c1863tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8f3dfcf4032f0f433d00f703d30f733d
noncomputable def c1863tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1863tll c1863tlr
noncomputable def c1863trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e3038cf2f3c800efcc80f20ccb3323ccb0f2
noncomputable def c1863trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccccef33b033fc380ce0c3b30e3c3b0ce
noncomputable def c1863tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1863trl c1863trr
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1863t⟩
theorem c1863tll_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tll.values = true := by
  decide +kernel
theorem c1863tlr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tlr.values = true := by
  decide +kernel
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1863tll c1863tlr (by decide +kernel) c1863tll_closed c1863tlr_closed
theorem c1863trl_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863trl.values = true := by
  decide +kernel
theorem c1863trr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863trr.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1863trl c1863trr (by decide +kernel) c1863trl_closed c1863trr_closed
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 795509287
noncomputable def c1864tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c1864tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf40320cf733d3cf703d30f4cf130c4f3100f7c3d
noncomputable def c1864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1864tll c1864tlr
noncomputable def c1864trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00ec3c8cf2f3c8f32fcc833230cbc32ccc80f2
noncomputable def c1864trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf0f3333bccec0cff0e033b30ef03830e3c3b0ce
noncomputable def c1864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1864trl c1864trr
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1864t⟩
theorem c1864tll_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tll.values = true := by
  decide +kernel
theorem c1864tlr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tlr.values = true := by
  decide +kernel
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1864tll c1864tlr (by decide +kernel) c1864tll_closed c1864tlr_closed
theorem c1864trl_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864trl.values = true := by
  decide +kernel
theorem c1864trr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864trr.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1864trl c1864trr (by decide +kernel) c1864trl_closed c1864trr_closed
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 859509287
noncomputable def c1865tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c1865tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8f3dfcf4032f0f433d00f703d30f733d
noncomputable def c1865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1865tll c1865tlr
noncomputable def c1865trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e3038cf2f3c800efcc80f20ccb3323ccb0f2
noncomputable def c1865trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccccef33b033fc380ce0c3b30e3c3b0ce
noncomputable def c1865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1865trl c1865trr
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1865t⟩
theorem c1865tll_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tll.values = true := by
  decide +kernel
theorem c1865tlr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tlr.values = true := by
  decide +kernel
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1865tll c1865tlr (by decide +kernel) c1865tll_closed c1865tlr_closed
theorem c1865trl_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865trl.values = true := by
  decide +kernel
theorem c1865trr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865trr.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1865trl c1865trr (by decide +kernel) c1865trl_closed c1865trr_closed
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 1051509287
noncomputable def c1866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130f7fc03030f0c3303cc00003c00fc00fc0
noncomputable def c1866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f33cc80f23cf4c320cc80ce
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1866t⟩
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tl.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tr.values = true := by
  decide +kernel
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 1115509287
noncomputable def c1867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33d00f4c3d33c4f0c00c4ff1f303f003303c000000c003c00c0c
noncomputable def c1867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cf3330338f0efc3bcce30380f2003833200c8c323ccbc0e
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1867t⟩
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tl.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tr.values = true := by
  decide +kernel
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 7707509387
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c30cc00003c00fc03cc0
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f203383320cf4f3d30c8f32
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 91509487
noncomputable def c1869tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3cf0f333cc0f0cc0f300c3cfc033003c00c000003000f0030c0
noncomputable def c1869tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d0cf4c3df0f733d00f4f31fcc4c3100c7031f0c703d
noncomputable def c1869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1869tll c1869tlr
noncomputable def c1869trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038c0ef3cb0f233c800efccb3323ccbc32c0c8c320cc80f2
noncomputable def c1869trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33c0cc03f00ff0333380cec338f0e0c3b30efc3bcce
noncomputable def c1869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1869trl c1869trr
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1869t⟩
theorem c1869tll_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tll.values = true := by
  decide +kernel
theorem c1869tlr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tlr.values = true := by
  decide +kernel
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1869tll c1869tlr (by decide +kernel) c1869tll_closed c1869tlr_closed
theorem c1869trl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869trl.values = true := by
  decide +kernel
theorem c1869trr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869trr.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1869trl c1869trr (by decide +kernel) c1869trl_closed c1869trr_closed
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 155509487
noncomputable def c1870tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf003130f3c3c3cf3f003303c000000c003c03cc0
noncomputable def c1870tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032ccf4f3dfcf4c3df0f403dccc70f1c0f433d
noncomputable def c1870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1870tll c1870tlr
noncomputable def c1870trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0e33cbcf2003bf3203cb332f0c83323ccb0f2
noncomputable def c1870trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cccef33bc03fc380ce0c3b30e3c3b0ce
noncomputable def c1870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1870trl c1870trr
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1870t⟩
theorem c1870tll_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tll.values = true := by
  decide +kernel
theorem c1870tlr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tlr.values = true := by
  decide +kernel
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1870tll c1870tlr (by decide +kernel) c1870tll_closed c1870tlr_closed
theorem c1870trl_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870trl.values = true := by
  decide +kernel
theorem c1870trr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870trr.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1870trl c1870trr (by decide +kernel) c1870trl_closed c1870trr_closed
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 219509487
noncomputable def c1871tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf003130f3c3c3cf3f003303c000000c003c03cc0
noncomputable def c1871tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8f3dfcf4032f0f433d00f703d30f733d
noncomputable def c1871tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1871tll c1871tlr
noncomputable def c1871trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e3038cf2f3c800efcc80f20ccb3323ccb0f2
noncomputable def c1871trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cccef33bc03fc380ce0c3b30e3c3b0ce
noncomputable def c1871tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1871trl c1871trr
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1871t⟩
theorem c1871tll_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tll.values = true := by
  decide +kernel
theorem c1871tlr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tlr.values = true := by
  decide +kernel
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1871tll c1871tlr (by decide +kernel) c1871tll_closed c1871tlr_closed
theorem c1871trl_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871trl.values = true := by
  decide +kernel
theorem c1871trr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871trr.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1871trl c1871trr (by decide +kernel) c1871trl_closed c1871trr_closed
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 411509487
noncomputable def c1872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30f0f3c00c4cc00003c00fc03cc0
noncomputable def c1872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3033bc03fc0cf323cf4c320cc80f2
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1872t⟩
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tl.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tr.values = true := by
  decide +kernel
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 475509487
noncomputable def c1873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30f0f3c00c4cc00003c00fc03cc0
noncomputable def c1873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3033bc03fc0cf323cf4c320cc80f2
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1873t⟩
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tl.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tr.values = true := by
  decide +kernel
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 539509487
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d0cf403130f0f3c00f7f003303c000000c003c03cc0
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc33c380cef00c0f2003833200c8c323cc8c0e
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 731509487
noncomputable def c1875tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0cc0f300f000000c00f003f00
noncomputable def c1875tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7c3d0cf403d3cf3f3c00c4c3d
noncomputable def c1875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1875tll c1875tlr
noncomputable def c1875trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e3038f3200c8c320cc80f2
noncomputable def c1875trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fccccce3c3bf0e033bcce
noncomputable def c1875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1875trl c1875trr
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1875t⟩
theorem c1875tll_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tll.values = true := by
  decide +kernel
theorem c1875tlr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tlr.values = true := by
  decide +kernel
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1875tll c1875tlr (by decide +kernel) c1875tll_closed c1875tlr_closed
theorem c1875trl_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875trl.values = true := by
  decide +kernel
theorem c1875trr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875trr.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1875trl c1875trr (by decide +kernel) c1875trl_closed c1875trr_closed
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 795509487
noncomputable def c1876tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3cc030f3c3c3c03f000000c00f000cc0
noncomputable def c1876tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf7cf100c7c31fcc403d
noncomputable def c1876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1876tll c1876tlr
noncomputable def c1876trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380f2f3c800e0cc8f3200c8c32f0cbf32
noncomputable def c1876trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f33bc33fccc0ce0c38f0efc38cce
noncomputable def c1876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1876trl c1876trr
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1876t⟩
theorem c1876tll_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tll.values = true := by
  decide +kernel
theorem c1876tlr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tlr.values = true := by
  decide +kernel
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1876tll c1876tlr (by decide +kernel) c1876tll_closed c1876tlr_closed
theorem c1876trl_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876trl.values = true := by
  decide +kernel
theorem c1876trr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876trr.values = true := by
  decide +kernel
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1876trl c1876trr (by decide +kernel) c1876trl_closed c1876trr_closed
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 859509487
noncomputable def c1877tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3303cc030f0f000000c00f003f00
noncomputable def c1877tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320cf4f3dfcf4c3dfcf003100f7c3d
noncomputable def c1877tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1877tll c1877tlr
noncomputable def c1877trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ef3c800e303bf32f0c83323cc80f2
noncomputable def c1877trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fccccce3c3bf0e033bcce
noncomputable def c1877tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1877trl c1877trr
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1877t⟩
theorem c1877tll_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tll.values = true := by
  decide +kernel
theorem c1877tlr_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tlr.values = true := by
  decide +kernel
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1877tll c1877tlr (by decide +kernel) c1877tll_closed c1877tlr_closed
theorem c1877trl_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877trl.values = true := by
  decide +kernel
theorem c1877trr_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877trr.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1877trl c1877trr (by decide +kernel) c1877trl_closed c1877trr_closed
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 1115509487
noncomputable def c1878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f433d30f0f3c00c7cc03f03f000003c003303fc0
noncomputable def c1878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff30f3bc33fcccf3203c8c3233f4ffd0cc80ce
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1878t⟩
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tl.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tr.values = true := by
  decide +kernel
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 1179509487
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf4c3d3cf3fc030f0031f303f003303c000000c003c00fc0
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccce3f3bf330c38f3203c8c323cf40320cc80ce
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 7707509587
noncomputable def c1880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f300c3c3cf3f000003c000c00cc0
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f203383320cf4f3d30c8f32
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1880t⟩
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tl.values = true := by
  decide +kernel
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 94709247
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf331fccc40031f00c40331f0300f00c00000f00000303f00c
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc0fc0ce00c0cf3030c3cbf0f2cc0f43032cc0c800ce
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 94709267
noncomputable def c1882tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc7f00c000c400c00000330003c000f00c
noncomputable def c1882tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ff0f20033830f20c0f7c0320c0c8f0f2
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1882t⟩
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tl.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tr.values = true := by
  decide +kernel
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 94709287
noncomputable def c1883tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc7f331000c7c03100cc7c0c03c030f00000003000000303f00c
noncomputable def c1883tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf303fcc0fc0cef000c03030c3cbf0f2cc0f43032cc0c800ce
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1883t⟩
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tl.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tr.values = true := by
  decide +kernel
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 94709327
noncomputable def c1884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0c0cc320cc4c3d33c8c0cf0300c00003c000030031
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1884t⟩
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  decide +kernel
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 94709347
noncomputable def c1885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0cc3d30c8cf2f0300310003c000300331
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1885t⟩
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  decide +kernel
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 94709527
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff03c00003c000303c3c
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cff20338c3200c433130f4cf2
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 94709547
noncomputable def c1887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331f3f3ffc00c43c00003c000303c3c
noncomputable def c1887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0ce0f38cf233f4ffd30c8ff2
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1887t⟩
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tl.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tr.values = true := by
  decide +kernel
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 1438709207
noncomputable def c1888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e033830303c4c3d0003c0000c4c32
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1888t⟩
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  decide +kernel
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 2718709207
noncomputable def c1889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e033830303c4c3d0003c0000c4c32
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1889t⟩
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  decide +kernel
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 5278709207
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303003cc0e033800303c4c3d0003c0000c4c32
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 7838709207
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e033830303c4c3d0003c0000c4c32
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 9118709207
noncomputable def c1892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e033830303c4c3d0003c0000c4c32
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1892t⟩
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  decide +kernel
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 11678709207
noncomputable def c1893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303003cc0e033800303c4c3d0003c0000c4c32
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1893t⟩
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  decide +kernel
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 15518709207
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32f3c4c3df0f7c3103c40310003c0030c4cf1
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff338303f0380ce333803f
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 16798709207
noncomputable def c1895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e033830303c4c3d0003c0000c4c32
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1895t⟩
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  decide +kernel
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 18078709207
noncomputable def c1896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cb0f130f70310003c0000c40f1
noncomputable def c1896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcf0300fc303033b0ce300f303
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1896t⟩
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tl.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tr.values = true := by
  decide +kernel
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 21918709207
noncomputable def c1897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e033830303c4c3d0003c0000c4c32
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1897t⟩
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  decide +kernel
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 222709247
noncomputable def c1898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf03c33b0f2033830330cb03130f4c0c0003c0000c40f2
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1898t⟩
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  decide +kernel
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 222709267
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03dfc0300031300f4300c0000330003c000f00c
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033c3cbf0f20033800f2300cbc0320c0c830f2
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 222709287
noncomputable def c1900tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f70032000f7003d0c0f7300c000c4f0000000030000c0330031
noncomputable def c1900tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f330300c0f030330c0f00ce30338c0f2003cb00f200338c003
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c1900t⟩
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tl.values = true := by
  decide +kernel
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tr.values = true := by
  decide +kernel
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 222709327
noncomputable def c1901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3203c80ce30300310003c000030c3d
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1901t⟩
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  decide +kernel
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 222709347
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3203c80ce00c403d0003c003030c3d
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 222709367
noncomputable def c1903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3030038c3203c80ce30f403100f7c000000c003030032
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1903t⟩
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  decide +kernel
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 222709427
noncomputable def c1904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330c80f203380310003c0030f0c3d
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1904t⟩
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  decide +kernel
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 222709487
noncomputable def c1905tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f40031f00f4303c0000330003c003f03c
noncomputable def c1905tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cf003fc00ff0f20c0c800f23c3c800ce
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1905t⟩
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tl.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tr.values = true := by
  decide +kernel
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 222709527
noncomputable def c1906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c0003c000f000fc
noncomputable def c1906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3f23fc80ce30c80f200c433130f4cf2
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1906t⟩
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tl.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tr.values = true := by
  decide +kernel
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 222709547
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33830303c83fd30c83f230f4ffc00c4c3c0003c0033f00fd
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 222709567
noncomputable def c1908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330c80f203380310003c0030f0c3d
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1908t⟩
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  decide +kernel
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 1566709207
noncomputable def c1909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0338303030cc3d0003c0000c4c32
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1909t⟩
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  decide +kernel
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 2846709207
noncomputable def c1910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0338303030cc3d0003c0000c4c32
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1910t⟩
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  decide +kernel
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 5406709207
noncomputable def c1911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0030c0c0c330f4c320003c0000c40ce
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1911t⟩
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  decide +kernel
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 7966709207
noncomputable def c1912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0338303030cc3d0003c0000c4c32
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1912t⟩
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  decide +kernel
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 9246709207
noncomputable def c1913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0338303030cc3d0003c0000c4c32
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1913t⟩
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  decide +kernel
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 11806709207
noncomputable def c1914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0030c0c0c330f4c320003c0000c40ce
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1914t⟩
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  decide +kernel
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 15646709207
noncomputable def c1915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbcf130f7c3d30c7c310003c0000c4cf1
noncomputable def c1915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0c0c0c30338ccef33803f
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1915t⟩
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tl.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tr.values = true := by
  decide +kernel
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 16926709207
noncomputable def c1916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0338303030cc3d0003c0000c4c32
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1916t⟩
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  decide +kernel
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 18206709207
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc338c32033b0310003c0000c4c3d
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f303c00cc030c0cf03
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 22046709207
noncomputable def c1918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fcc0e033830303c4c3d0003c0000c4c32
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1918t⟩
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  decide +kernel
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 24606709207
noncomputable def c1919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0338303030cc3d0003c0000c4c32
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1919t⟩
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  decide +kernel
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 414709207
noncomputable def c1920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0cf3d30c8f32f3000310003c00fc00c3d
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1920t⟩
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  decide +kernel
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 478709207
noncomputable def c1921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0cf3d30c8f32f3000310003c00fc00c3d
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1921t⟩
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  decide +kernel
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 542709267
noncomputable def c1922tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xed6800284c3c16014e8e1b05800284c82da000a131b0580001000000000040005580001005c1600004000038a6eb20
noncomputable def c1922tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16d800029ad000a000a6b60b800029ad3b60000a6b400000022816b5a000a1300768a7484c000f375a1300004dd699d
noncomputable def c1922tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569407903820) c1922tll c1922tlr
noncomputable def c1922trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b0580536c25b600001629ad8000058a0000014dc58002800058a01e029d26b40004dc83820000eb4ce0a0b8000058a
noncomputable def c1922trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x29b900ced800535d201e029b9769ad680536c282da014db08ed680536c25b5a014db08003ce936c2
noncomputable def c1922tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809943234) c1922trl c1922trr
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844688464301) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26eb0a7400a629b80010000), (unpackWindows 14 3 5 0x1ad82db03b6105c007835ad5b5a76b60b680ed6c16001c0028000), c1922t⟩
theorem c1922tll_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tll.values = true := by
  decide +kernel
theorem c1922tlr_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tlr.values = true := by
  decide +kernel
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569407903820) c1922tll c1922tlr (by decide +kernel) c1922tll_closed c1922tlr_closed
theorem c1922trl_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922trl.values = true := by
  decide +kernel
theorem c1922trr_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922trr.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809943234) c1922trl c1922trr (by decide +kernel) c1922trl_closed c1922trr_closed
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844688464301) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 542709287
noncomputable def c1923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4c0c3c300313c03f000000c00f003cc0
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f0030c0f3033cc80f23cf403230c80ce
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1923t⟩
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tl.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 542709327
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cf30000c3030f000000c00f003f00
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cc80f2033803200f4c3d3cf4c32
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 542709347
noncomputable def c1925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f300c0c3c30f000000c00f003f00
noncomputable def c1925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f20338c3230f4f3d00c8f32
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1925t⟩
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tl.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tr.values = true := by
  decide +kernel
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 542709367
noncomputable def c1926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4c0c3c300313c03f000000c00f003cc0
noncomputable def c1926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30300380ce000cf323cf403230c80f2
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1926t⟩
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tl.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tr.values = true := by
  decide +kernel
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 542709427
noncomputable def c1927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f300c3c3cf0f000000c00f003f00
noncomputable def c1927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f20338c3230f4f3d00c8f32
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1927t⟩
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tl.values = true := by
  decide +kernel
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tr.values = true := by
  decide +kernel
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 542709527
noncomputable def c1928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfc03f0cfc3cf0c3cf0f3f3c0f03f00f303c000000c003c03fc0
noncomputable def c1928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033fc80ce03c8c323cc8cf23cf403d30f40313ff3ffc0cc4032
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1928t⟩
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tl.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tr.values = true := by
  decide +kernel
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 542709547
noncomputable def c1929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff003130f0f3c33f3f00f303c000000c003c03fc0
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0cf3203c83f20ff403230f4f3d03f4c32
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1929t⟩
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tl.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 542709567
noncomputable def c1930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f300c3c3cf0f000000c00f003f00
noncomputable def c1930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f20338c3230f4f3d00c8f32
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1930t⟩
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tl.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tr.values = true := by
  decide +kernel
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 606709207
noncomputable def c1931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30330c8f32033803130f7f000003c00f300f3d
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1931t⟩
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  decide +kernel
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 734709267
noncomputable def c1932tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa000a6b60b800029ad00000008a05ad6800284c000e29d21700000a74ba582da000a1300048053a383c16000a13170580001000000000040005580001006c1600004016d6800284c
noncomputable def c1932tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7800535d2000029b920d6d680536c23c16014db0a0b680536c26b5a014db096d8000058a6b600001628002800058a6b60000a6b40004e9738282e000016280000053716
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569810557357) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x14e8014c0010000), (unpackWindows 11 3 5 0xd6c16d8417001e0d6b56d6c16d3c16001c0028000), c1932t⟩
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tl.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tr.values = true := by
  decide +kernel
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569810557357) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 734709287
noncomputable def c1933tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa000aab64d90002cb500000008a05ef78002964000e2ada5900000ab6ca5935e000a5900048055b403c9a000a551b2680001000000000040005580001007c9a0000401af78002964
noncomputable def c1933tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ef9000068b01e40155b6e4d9000068b7bde0165f280000ab04836be40001a2cf2680597ca935e0165f28002800058a7be4000b2d400056d938200000156059af780597ca
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1853546835125) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x156c01540010000), (unpackWindows 11 3 5 0xf7c9af949b201e4f7bdaf7c9af3c9a001c0028000), c1933t⟩
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  decide +kernel
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1853546835125) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 734709327
noncomputable def c1934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3000c3030cc00003c00fc03cc0
noncomputable def c1934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0f20338c3230f433d3cf4f32
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1934t⟩
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tl.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tr.values = true := by
  decide +kernel
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 734709347
noncomputable def c1935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c30cc00003c00fc03cc0
noncomputable def c1935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0f20338c3230f433d3cf4f32
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1935t⟩
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tl.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tr.values = true := by
  decide +kernel
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 734709367
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc03030f0c3c03f000000c00f000cc0
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc00e033803330c8f3230f433d3cf40f2
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 734709427
noncomputable def c1937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0f20338c320cf4f3d3cc803130f0f3c3300000f003f00f300c3d
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1937t⟩
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  decide +kernel
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 734709527
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfc03f0cfc3cf0c3cf0f3f3c3f03cc00f03f000003c003303fc0
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33833333c8f3203c8ff23cf4c3d0cf40313ff3ffc0cc4c32
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 734709547
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc3ff3fc030f0f3c3303cc00003c00fc00fc0
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0cccf3203c83f203f43fd30f433d3cf4c32
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 734709567
noncomputable def c1940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0f20338c320cf4f3d3cc803130f0f3c3300000f003f00f300c3d
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1940t⟩
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  decide +kernel
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 3358709207
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0380ce30c8c3df0f4c0e33c40f1c3c40310003c00c0c7cf1
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3cc0ff03f30f003cf33fccc333333bccecccf00f
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 5918709207
noncomputable def c1942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33b0cef0cbc3d30cbc0ef3c4c3133c40310003c00c0c4c3d
noncomputable def c1942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3cc0ff03f30f03ccf33fccc333f33b033cccf0f3
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1942t⟩
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tl.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tr.values = true := by
  decide +kernel
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 14878709207
noncomputable def c1943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc0e033833333c4c3d0003c0000c4c32
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1943t⟩
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  decide +kernel
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 16158709207
noncomputable def c1944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c3df0f4c32f0c4cf10003c0000c7cf1
noncomputable def c1944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc3330338ccef338c3f
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1944t⟩
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tl.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tr.values = true := by
  decide +kernel
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 18718709207
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e033bc3d30cbc32f0c4cf10003c0000c4c3d
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33cfcf3f33bc330cccc3f
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 23838709207
noncomputable def c1946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc0e033833333c4c3d0003c0000c4c32
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1946t⟩
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  decide +kernel
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 25118709207
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f4ffd3fc4c3d3cf7fc000c7f000003c00f300cf1
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff0ccc3f330ffcce0f3bf0e3ccbc0e033bfce
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 862709247
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f7c0310c0f7f00c00000f0003c0300031
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcccc03333cccc00cecc0c830f2fc3cbc0ce
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 862709267
noncomputable def c1949t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333fc3c800ce0c3cbc0320c0c8f0f2f00f7f00c000c4f0000000330003c030303d
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1949t⟩
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949t.values = true := by
  decide +kernel
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 862709287
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c8303dcc0f7f00c00000f0003c0300031
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcccc03333cccfc0ce0c3cbf0f20033bc033
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 862709327
noncomputable def c1951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0cccc3d30c8cf23033c0c0003c000030031
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1951t⟩
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  decide +kernel
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 862709347
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33330c8cf203380310003c00f030c3d
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 862709527
noncomputable def c1953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c0003c000f00cfc
noncomputable def c1953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccff20338c3200c433130f4cf2
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1953t⟩
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tl.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tr.values = true := by
  decide +kernel
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 862709547
noncomputable def c1954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303383ce33c8ffd30c8ff230f7ffc00c7c3c0003c00f3f0cfd
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1954t⟩
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  decide +kernel
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 3486709207
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ce3338c0ef0f4c3203380f1c3c40310003c00c0c4c3d
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30fc03fc0fcc3ccf3f3ccf330ccf333fccc00f
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
