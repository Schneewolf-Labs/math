import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c671M : Machine 4 := unpackMachine4 743171277
noncomputable def c671tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc330ccccfc0ff000c0c300fc0c0c
noncomputable def c671tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73c13f04c3dc304cc13f30c0103043c1
noncomputable def c671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c671tll c671tlr
noncomputable def c671trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3023c0803e3ff700233f43fdcff4302
noncomputable def c671trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f30ffb3feccf80fec3f8033
noncomputable def c671tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c671trl c671trr
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c671t⟩
theorem c671tll_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tll.values = true := by
  decide +kernel
theorem c671tlr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tlr.values = true := by
  decide +kernel
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c671tll c671tlr (by decide +kernel) c671tll_closed c671tlr_closed
theorem c671trl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671trl.values = true := by
  decide +kernel
theorem c671trr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671trr.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c671trl c671trr (by decide +kernel) c671trl_closed c671trr_closed
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 755971277
noncomputable def c672tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x68cdb36a8000176e6a6000055dba9801a201cdaa0d150079a9800000000601464800018001a200014300004db9a98
noncomputable def c672tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22a30003ca50000000c80400037352010000edd4804068ddb955401a3575daa0068807955401a336e5550068d5db554
noncomputable def c672tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28149757608) c672tll c672tlr
noncomputable def c672trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd1500039e600019a90c080006ea4302000d9abb718d150000302000c39b7314003366dcc5000cebb73140000064302
noncomputable def c672trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcedd624c0030f35893000cdcd624e2a300004833454d9b6798d153aed9e634559abafb80030003893
noncomputable def c672tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 899005471206) c672trl c672trr
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28067452713) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x55dbbb7336e403cd5d776eadcd479addb39b6601cf3573aed6cda39b40018000), (unpackWindows 5 3 5 0xd1345515180030000), c672t⟩
theorem c672tll_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tll.values = true := by
  decide +kernel
theorem c672tlr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tlr.values = true := by
  decide +kernel
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28149757608) c672tll c672tlr (by decide +kernel) c672tll_closed c672tlr_closed
theorem c672trl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672trl.values = true := by
  decide +kernel
theorem c672trr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672trr.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 899005471206) c672trl c672trr (by decide +kernel) c672trl_closed c672trr_closed
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 2) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28067452713) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 707979277
noncomputable def c673tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c03303f000c0c3003c000c
noncomputable def c673tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4fc103f43c13f300c1c3073c1
noncomputable def c673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c673tll c673tlr
noncomputable def c673trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3b00e0c38f02c008302cc0800e
noncomputable def c673trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcc033c3383cecf380f3
noncomputable def c673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c673trl c673trr
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c673t⟩
theorem c673tll_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tll.values = true := by
  decide +kernel
theorem c673tlr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tlr.values = true := by
  decide +kernel
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c673tll c673tlr (by decide +kernel) c673tll_closed c673tlr_closed
theorem c673trl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673trl.values = true := by
  decide +kernel
theorem c673trr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673trr.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c673trl c673trr (by decide +kernel) c673trl_closed c673trr_closed
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 711179277
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd03f70fd3f043c1cf0403d0304fcc0004c0c00c0c3033330c1
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3f303cf3ce00cf0f3cc3b00e0c3b302c0083023c0b0ce
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 714379277
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x302c0008c002003f703c130f0700fdc030730cc00304300c000c030300c33003c1
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fccc3f3c03cf0033003cc03f3300383f02cfc0b0f0230c080f0233c080033
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 717579277
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300080302003f703c130f0700fdc030730cc00304300c000c030300c33003c1
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f330fcf00f3c00cc00f300fcc3f02cfc0b0f0230c080f0233c08c00e
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 723979277
noncomputable def c677tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x69f71e55c9c26000e9d15a9818c7d09c26c631f415a9b18c7d00001dc7ae62709800c7d000000000601464800018001a60001432709818c7d0
noncomputable def c677tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x34e0c63fb366a30003ea501a6c7f7104d38018fecd0000000c80400063d720156a6063e9d2709b18fa7456a6c63e9d0d35007dc19
noncomputable def c677tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2682611366516) c677tll c677tlr
noncomputable def c677trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x84e806318f8069bfb882a84e800318fb53a000c63e0001eb90c0a13a000060e34d4c7f71a4d35000030200000190c080698fb882a
noncomputable def c677trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ab4c7f678c00363d799334e001f678cd3831fd9e334d4fee35ea6a3000048384e8c6318fb53a318c63e000cfee3d380030003993
noncomputable def c677tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3657703147070) c677trl c677trr
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2657831419597) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xee3cc7f403ebfb8c7aec63c0c7b18c031800300018000), (unpackWindows 9 3 5 0x4d5a56a7384c0699a7034d535180030000), c677t⟩
theorem c677tll_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tll.values = true := by
  decide +kernel
theorem c677tlr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tlr.values = true := by
  decide +kernel
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2682611366516) c677tll c677tlr (by decide +kernel) c677tll_closed c677tlr_closed
theorem c677trl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trl.values = true := by
  decide +kernel
theorem c677trr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trr.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3657703147070) c677trl c677trr (by decide +kernel) c677trl_closed c677trr_closed
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2657831419597) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 727179277
noncomputable def c678tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x69bb96cf00000000c804069818ecf001a6e63b3c0069d98ecf09c26000e9b0069b1d9a6c00000000601464800018001a60001430069f2d9a6c
noncomputable def c678tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1a6c731d4400331d9dcd000dcb67736709800c7510001cb72c666a30003da50000eceec640005b3bb190000c772c64069b1dcb41
noncomputable def c678tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 907580783385) c678tll c678tlr
noncomputable def c678trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3598ee4e000cee5b9380698f7682a34e0063b938003398ee4e0000ee58c080005b9630234d40000c08000006430200019dd8c0a13a000060e
noncomputable def c678trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdcb7276c0033b3b9db000d6cee76c00331dc9db9a8c000120c003000399334e8e639998d3a598e66634e8ee59998d38007b9db
noncomputable def c678tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 908924085862) c678trl c678trr
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28440315729) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xe5b8c772d9dbb3b00f7cb658ecbb96b31ce6380c772cc639800300018000), (unpackWindows 7 3 5 0x1384c0699a7034d535180030000), c678t⟩
theorem c678tll_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tll.values = true := by
  decide +kernel
theorem c678tlr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tlr.values = true := by
  decide +kernel
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 907580783385) c678tll c678tlr (by decide +kernel) c678tll_closed c678tlr_closed
theorem c678trl_closed : every (GhostNGram.checkLocal c678M c678S 2) c678trl.values = true := by
  decide +kernel
theorem c678trr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678trr.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 908924085862) c678trl c678trr (by decide +kernel) c678trl_closed c678trr_closed
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28440315729) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 730379277
noncomputable def c679tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300c0ffc33ff00c03033f0000c03030cc0c333f0
noncomputable def c679tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0400c1c03043fcccc33033ccccf333fcc
noncomputable def c679tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c679tlll c679tllr
noncomputable def c679tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff04cfc10ff040fc130f0433c1ccf070fc1
noncomputable def c679tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc008c0020c00b0ffdc03f4c0fd03ff4cffd
noncomputable def c679tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c679tlrl c679tlrr
noncomputable def c679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c679tll c679tlr
noncomputable def c679trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0b030230c0b3c02c3008cc020f0080302
noncomputable def c679trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c38c00e03c383f0203c0b0f0233c0b3f02
noncomputable def c679trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c679trll c679trlr
noncomputable def c679trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccc0f33c3ccf003330338c3ce33f38c033
noncomputable def c679trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fcc0ff3c3fcf03f3c03ccc0f300fccc3f3
noncomputable def c679trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c679trrl c679trrr
noncomputable def c679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c679trl c679trr
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 5 3 2 0x330ccc00), c679t⟩
theorem c679tlll_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tlll.values = true := by
  decide +kernel
theorem c679tllr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tllr.values = true := by
  decide +kernel
theorem c679tll_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c679tlll c679tllr (by decide +kernel) c679tlll_closed c679tllr_closed
theorem c679tlrl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tlrl.values = true := by
  decide +kernel
theorem c679tlrr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tlrr.values = true := by
  decide +kernel
theorem c679tlr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c679tlrl c679tlrr (by decide +kernel) c679tlrl_closed c679tlrr_closed
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c679tll c679tlr (by decide +kernel) c679tll_closed c679tlr_closed
theorem c679trll_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trll.values = true := by
  decide +kernel
theorem c679trlr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trlr.values = true := by
  decide +kernel
theorem c679trl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c679trll c679trlr (by decide +kernel) c679trll_closed c679trlr_closed
theorem c679trrl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trrl.values = true := by
  decide +kernel
theorem c679trrr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trrr.values = true := by
  decide +kernel
theorem c679trr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c679trrl c679trrr (by decide +kernel) c679trrl_closed c679trrr_closed
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c679trl c679trr (by decide +kernel) c679trl_closed c679trr_closed
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 733579277
noncomputable def c680tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x64d101d75d3019345f7d874c064d100075d3019345f61d74c064d100001d300000000000c00a189000003000064c00002830e4d100001d30
noncomputable def c680tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1937d87547c19345d75d756133930000d47c0064c001d51f064d101d75d5819345d75d74c064d100075d5819345f61d756064d161d75d58
noncomputable def c680tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110850452446512) c680tlll c680tllr
noncomputable def c680tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x64ca0037d8190006df7d8760000000000c40100001875f1004019361d7d47c0064d875d51f0019375d7547c0064c075f51f0019375d7d47c
noncomputable def c680tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x601d7df4d0064c075d7d14019361d75f450064dd75d7d15339300075f454ca1800037c94019375f7d8390064c001d7d1401937d875f45
noncomputable def c680tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1979176985) c680tlrl c680tlrr
noncomputable def c680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1730902709372) c680tll c680tlr
noncomputable def c680trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1930df60e2a00001d7c4180800007df60602393500000303864ca0000060200019875f7d34000675d7df4d00001f61d7db4000000310602
noncomputable def c680trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x64d47d87567e19351875d31d864d475d74c7619350001d59f864d47d874c7619350000031d864d47df60c7619350001d31d864d401d74c76
noncomputable def c680trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 27883085902) c680trll c680trlr
noncomputable def c680trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1930003115300019875f4c4c000675d7d31300001f6206c6c00060000d31319351875d59f864d475d7567e4ca180000240c000601d7d313
noncomputable def c680trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x675f7d3630064d8756454c019375d591531933800df4d8c019375d311530064df60c454c019301d311530064d874c454c019301d59153
noncomputable def c680trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 338181430120787) c680trrl c680trrr
noncomputable def c680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110861726733950) c680trl c680trr
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110835956965197) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x1d7df75d7d875f01d7c00df75d75875d01d75f61d00075f7d80000c0000), (unpackWindows 7 3 6 0x133930064c64ce193293286000180000), c680t⟩
theorem c680tlll_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tlll.values = true := by
  decide +kernel
theorem c680tllr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tllr.values = true := by
  decide +kernel
theorem c680tll_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110850452446512) c680tlll c680tllr (by decide +kernel) c680tlll_closed c680tllr_closed
theorem c680tlrl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tlrl.values = true := by
  decide +kernel
theorem c680tlrr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tlrr.values = true := by
  decide +kernel
theorem c680tlr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1979176985) c680tlrl c680tlrr (by decide +kernel) c680tlrl_closed c680tlrr_closed
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1730902709372) c680tll c680tlr (by decide +kernel) c680tll_closed c680tlr_closed
theorem c680trll_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trll.values = true := by
  decide +kernel
theorem c680trlr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trlr.values = true := by
  decide +kernel
theorem c680trl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 27883085902) c680trll c680trlr (by decide +kernel) c680trll_closed c680trlr_closed
theorem c680trrl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trrl.values = true := by
  decide +kernel
theorem c680trrr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trrr.values = true := by
  decide +kernel
theorem c680trr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 338181430120787) c680trrl c680trrr (by decide +kernel) c680trrl_closed c680trrr_closed
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110861726733950) c680trl c680trr (by decide +kernel) c680trl_closed c680trr_closed
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110835956965197) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 739979277
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd03f70fdcf070c10f04fc13f30c0c3330cf000c0c303fc00c1
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3f303cf3fe00cf0f3ccfb03e0cfb302c0083023c0b0fe
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 743179277
noncomputable def c682tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c010304ccc00c0c303030fcc
noncomputable def c682tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff70fd33f4c3d0f073c13f040fd
noncomputable def c682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c682tll c682tlr
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf0f30fcc033c3fb3fe03cc33e00fb03ecc08ffdc0083023c0b33e
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c682t⟩
theorem c682tll_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tll.values = true := by
  decide +kernel
theorem c682tlr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tlr.values = true := by
  decide +kernel
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c682tll c682tlr (by decide +kernel) c682tll_closed c682tlr_closed
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 755979277
noncomputable def c683tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x69e36d7d001a7dc7d57006981ad7d001a6d6b5f40069edad7d00001dc7ee60069f71b7a800000000601464800018001a60001432709800d7d0
noncomputable def c683tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26a30003ea501a6d7f7104d35007dc190000d7f70640006dfdc1901a78dbe9d0000000320101a606be9d0069b5afa7401a7b6be9d000063f7201
noncomputable def c683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2682609744500) c683tll c683tlr
noncomputable def c683trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd3a000d6be34e806b5af80003fb830284e80001a380698fb882a34d40000c080000064302000cd6bfb340036dafecd000d8dbfb340007ee4302
noncomputable def c683trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x335fd9e3000db7f678c0030003993000d8fde64cd38007d9e3000cfee3f38d353fb8dfe34e9b6b5af8d3a636d6be34e9dc6dafa6a30000483
noncomputable def c683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 908978738878) c683trl c683trr
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 908387352269) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x3b8fedfd6bfa01f7b8dbfb8c7ef8dbf6d7b5af035f8db76d6b5ad035a00340018000), (unpackWindows 7 3 5 0x1384c0699a7034d535180030000), c683t⟩
theorem c683tll_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tll.values = true := by
  decide +kernel
theorem c683tlr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tlr.values = true := by
  decide +kernel
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2682609744500) c683tll c683tlr (by decide +kernel) c683tll_closed c683tlr_closed
theorem c683trl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trl.values = true := by
  decide +kernel
theorem c683trr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trr.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 908978738878) c683trl c683trr (by decide +kernel) c683trl_closed c683trr_closed
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 908387352269) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 765579277
noncomputable def c684tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c1cc33000c1c0304f00c000c030300c03030cc
noncomputable def c684tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c0bc00200c0b00fd30f07c3c1003f4c002
noncomputable def c684tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c684tll c684tlr
noncomputable def c684trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03e0fc0b3f023fc08cf02f0c080f02c3c0bcf02
noncomputable def c684trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fcf03f330fcf30f3003cf00f30c3cc03f3
noncomputable def c684tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c684trl c684trr
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c684t⟩
theorem c684tll_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tll.values = true := by
  decide +kernel
theorem c684tlr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tlr.values = true := by
  decide +kernel
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c684tll c684tlr (by decide +kernel) c684tll_closed c684tlr_closed
theorem c684trl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684trl.values = true := by
  decide +kernel
theorem c684trr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684trr.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c684trl c684trr (by decide +kernel) c684trl_closed c684trr_closed
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 1984787277
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080fdc3f400230300c100c0c3000330c1
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c0f3c3cc0cfcf08fc2cc08f020f08033
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 3264787277
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00830203f70fd00080c1c304c0c00c0c30000403d
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf03cf0f3003f3c23f0b0c23c080c20f08033
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 5824787277
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b0fdc00830203070c100c0c3030300fd
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc3cc00f033c0330f0b3c23f080f3
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 10944787277
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203f70fdc0080c100c0c3030330c1
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf03cf0f3033cfc23c083c2cf08033
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 14784787277
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203f70fdc0080c100c0c3030330c1
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff03cf0f303fcfc23c083c2cf08033
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 23744787277
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203f70fdc0080c100c0c3030330c1
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff03cf0f303fcfc23c083c2cf08033
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 707995277
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30020c0b0c103f70fd3333ccc00c0c3030300c1
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff300cc0f33c0bf02c03b0f3
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 711195277
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xb002c3040fdc3f7ccc0004c0c00c0c3033300c1
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0f30fcf3f3c038033cc08f02fc080f3
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 714395277
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00b0c103f70fd3333ccc00c0c3030300c1
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0f30fcf3f3c038033cc08f02fc080f3
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 717595277
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30020c0b0c103f70fd3333ccc00c0c3030300c1
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff300cc0f33c0bf02c03b0f3
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 727195277
noncomputable def c695tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x68bb8ecf0002fc7665b0068818ecf001a2e63b3c22ab800396c00000000601464800018001a2000143000bb1d996c
noncomputable def c695tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbf1cc749000dc7677162ab800c749002ec731d24068b1dc7290000c77080400071dca198a8c000f69400331d9dc5
noncomputable def c695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c695tll c695tlr
noncomputable def c695trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x179398e6663454063b978000398ee5e05e40639999579000060e00000190c080003b843020000ee50c080033b8ee46
noncomputable def c695trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdc77234c0003b3bb9b000cc77234c00371dc8938a8c000120c0030003893000cc77224cd15007bb9b
noncomputable def c695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101262616166) c695trl c695trr
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 898990342914) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xe3b8c7738ecb1d9771ce6380c771cc639800300018000), (unpackWindows 7 3 5 0x1155c00b80d1345515180030000), c695t⟩
theorem c695tll_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tll.values = true := by
  decide +kernel
theorem c695tlr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tlr.values = true := by
  decide +kernel
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c695tll c695tlr (by decide +kernel) c695tll_closed c695tlr_closed
theorem c695trl_closed : every (GhostNGram.checkLocal c695M c695S 2) c695trl.values = true := by
  decide +kernel
theorem c695trr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695trr.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101262616166) c695trl c695trr (by decide +kernel) c695trl_closed c695trr_closed
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 2) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 898990342914) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 730395277
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc0203f70fdc00bccc0304c0c00c0c3033330c1
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3c3cc3f3cfcc033c0cff02cc08f02c0380f3
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 739995277
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30020c0b0c103f70fd3333ccc00c0c3030300c1
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff300cc0f33c0bf02c0fb0f3
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 743195277
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc008302c3040fdc3f7ccc3004c0c00c0c3033300c1
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0f30fcf3f3c0f80333c0bf0200f80f3
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 746395277
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300830203f70fdc00bccc0304c0c00c0c3033330c1
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0f30fcf3f300cf0333c0bf02c0f80f3
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 765595277
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc008302c3040fdc3f4cccf330c0c00c0c30f0300c1
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3cc3f3cfcc0f3c3cf03e3c0bf0200cccf3
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 704651297
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f33c08302cc0803303340c1c30400c00c0c3030330cd
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 704659297
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc30400d033400100c0c3030300c1
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf02c008302cc08033
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 707867297
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3003b3023c0b033c3370c10334c0c00c0c300304302
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 711067297
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040cdc33400100c0c3030300c1
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc00e0c0b3023c08033
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 714267297
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc00ecc08f0200cc00203370cd030403030c0c0cc304302
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 717467297
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f3003b3023c08033c3370c10334c0c00c0c300304302
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 723867297
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc103340c13030f0cc3073303cc0c3000c30300cc0cf0
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cf033cc380ceccccf0200383020f373cdcc0830e
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 727067297
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0c103370cd000700100c0c3030300c1
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc0800e
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 730267297
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80cdc3340c100c0c3030330c1
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc00e0c0b3023c08033
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 733467297
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f3003b3023c08033c3370c10334c0c00c0c300304302
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 739867297
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300fb3023c0b033c3370c10334c0c00c0c300304302
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 743067297
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc03ecc08f02c0fb0cdc3040cd300403030c0c0c0304302
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 746267297
noncomputable def c713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f33c08302cc0803ec3370c10334c0c00c0c300304c02
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c713t⟩
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  decide +kernel
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 749467297
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3040cdc334c0c00c0c30f0c00c1
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccc3303cf03ecc08f0200fb033
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 759067297
noncomputable def c715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300fb3023c0b033c3370c10334c0c00c0c300304302
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c715t⟩
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  decide +kernel
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 765467297
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300fb3023c0b033c3370c10334c0c00c0c300304302
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 1984675297
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cc00fc0cf3023c080f3c3370c10334c0c00c0c300304302
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 4544675297
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0f3c3cc033cc08f02c0cc00203370cd030403030c0c0cc304302
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 9664675297
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0c103370cd000700100c0c3030300c1
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cc0f3c3ccf023008302cc08033
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 17344675297
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03cf0f33c08302cc0b033c3370c10334c0c00c0c300304c02
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 22464675297
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cc03fc0cf3023c080f3c3370c10334c0c00c0c300304302
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 704691297
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x307300c0cc33330c0ccc33330000c3303000cc0300c
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf3003ccc0f3033cc0302303340ccd33334c033
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 2) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 707899297
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3040cc1ccc303301ccc04300ccc0300330000c33030c0cc0330c
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3333ccc033003ccc0f3ccc080c0e3033403020cc08cc0e
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 711099297
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30403010cc040f010cfc03ff0000c330300c3c0300c
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3300cc033303ccc030200f340fcd030080c0e
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 2) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 714299297
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc030203038c0330cc0400c1000c330300c030c0cd
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 2) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 717499297
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10c030330103c0433f0000c330300c3c03ff0
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3300cc033303ccc030200f340fcd030080c0e
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 723899297
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd150003b2501a201d98a4068d99854c0000000c8040003313201000166626622aa80767b0000000006022a4800018001a200014322aad9f67b0
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd150eccae33454fb32b8cd150000483000c000e24c003331389300018990c080030eccc4634543b3ed54d153ecfb5500000190c080033eccc46
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28145837609) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2ccc59f600eccc4df678ecf7d983b300018000), (unpackWindows 4 3 5 0x1a268a80030000), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28145837609) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 727099297
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x67807662900016662464cf50003b25000158da4640000003201000118da46400032b6919019f6656360067d6318d8019ecac6360067800050c00000000601ea48000180019f18c63600678eccae0
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xccad9f2c00359987cb000d18d9f2ccf50000483000c000de4c00356367cb0000cc48c0800046d230200015b48c080035995b3d000d58c6cf400332b1b3d00000190c080030eccc3e
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 878910269) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb330cadab1b463600ed6655958d6318c623b300018000), (unpackWindows 4 3 5 0x19e67a80030000), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 878910269) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 730299297
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a201e98a400369f3d45000139ea86400000032010000f9ea864d150003d2501a2f9ce7a00688f4f9e801a3a7ce7a0068800050c000000006022a4800018005b201e9ec0068ce739e8
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd39ea34c00b0f4ccf3000da7ea34cd150000483000c000e24c0033e7a8d30001a672c680003f5430200013d50c0800b0f4fd65000d39cf51400069faa5900000190c080030f4ce46
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 870792517) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x139e9f3d69fa00f539cdf39e9f31e9e3d300018000), (unpackWindows 5 3 5 0x1601a268a80030000), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 2) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 870792517) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 733499297
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x33d4000f0940678078629000118e246400000032010000cbe08040005e38919019f865e380067de318e0019ecbc6380067800050c00000000601ea48000180019f18c638000a8f0cbe8
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x346387cb000d78e1f2c00332f879333d4000120c00300037930001866aa6c0005f0430200011c48c080006197c55000d78c70f400332f1c3d00000190c080030f0cd3e
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 878910525) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xcbe2f1c463800f1865d978de318c623c300018000), (unpackWindows 4 3 5 0x19e67a80030000), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 2) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 878910525) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 739899297
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4e78a193454000f09400061f6a1901a339ce78000000032010000f9e28640688f0f9d801a387ce780068800050c000000006022a4800018001b601e1ec0068be739e0
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x33e788d3000d39e234c0030003893000c3c33718d150000483000d87da34c00000643020000fb50c080034e73c45000d87cf1140033e73c45000c3c3edb40004f14302
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28051998249) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x273c3e7800f187da739be73c3e63c3c0018000), (unpackWindows 4 3 5 0x1a268a80030000), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 2) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28051998249) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 743099297
noncomputable def c732t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0302030f8c0330cc0400c1000c330300c030c0cd
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c732t⟩
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  decide +kernel
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 746299297
noncomputable def c733t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303ccc033003cc0c3e0cc0b3302330f8c0cdccc0400c1cc0300030cc0c0300c0cc040302
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c733t⟩
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  decide +kernel
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 749499297
noncomputable def c734tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19e01c6360067da368d0365e000e3600678e368d000000000601ea48000180019e0001430067c6368d0
noncomputable def c734tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x33d4000ec940004636919000168da4640000003201019f18c6360067da318d8019f1b4636000046d4919
noncomputable def c734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27797952728) c734tll c734tlr
noncomputable def c734trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16a48c080030e36a6500000190c080035a31b3d01b201c6cf40030e31b3d000d18c6cf400346d1b3d
noncomputable def c734trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd68d9f2c0030e367cb000d18d9f2c06c80767b3000c3b332f8cf50000483000c000de4c00346d47cb
noncomputable def c734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74261250) c734trl c734trr
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783554601) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb46d18d871b00768da91b46d18c6311c6201c40018000), (unpackWindows 5 3 5 0xd9019e67a80030000), c734t⟩
theorem c734tll_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tll.values = true := by
  decide +kernel
theorem c734tlr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tlr.values = true := by
  decide +kernel
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27797952728) c734tll c734tlr (by decide +kernel) c734tll_closed c734tlr_closed
theorem c734trl_closed : every (GhostNGram.checkLocal c734M c734S 2) c734trl.values = true := by
  decide +kernel
theorem c734trr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734trr.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74261250) c734trl c734trr (by decide +kernel) c734trl_closed c734trr_closed
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 2) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783554601) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 759099297
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19e01d98a4cfa0071b3d00016666464067c6cca640000000c804cf50003b257d1f18c6361f4780718d87d1e38c6360067800050c00000000601ea480001807d1e000e3600678ecca64
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcfa46367b3000d6665f2ccfa00767b333d4000120c003000379333e838d9ecc0003332302000c3b332f8067c63665133e918c6cf40678e3665100000190c0800346cccbe
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 891757468477) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1666631b0e3600ed18c471880718d983b300018000), (unpackWindows 5 3 5 0x19f4019e67a80030000), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 2) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 891757468477) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 765499297
noncomputable def c736tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d1f18c636274780718d84d1e38c63627478e318d84d1e000e36274780038d800000000601ea48000180019e000143134780718d8
noncomputable def c736tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x26838c6cf40678076629026801c6cf413a0071b3d00271b32990000000320100123b329900098ecca6400131b32990cf50003b25
noncomputable def c736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2699326331096) c736tll c736tlr
noncomputable def c736trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11b33338000006430200011b332980030ecccbe002638d9944004c636651026918c6cf413a4631b3d001238d9944009c636651
noncomputable def c736trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13a46367b3026838d9ecc13a0e367b3026918d9ecc09a00767b30001666520c00300037930001666666c13a00767b3
noncomputable def c736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890400408707) c736trl c736trr
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84303616829) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x231b0e3600ed18c471880718d983b300018000), (unpackWindows 8 3 5 0x4e804d000980cf33d400240030000), c736t⟩
theorem c736tll_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tll.values = true := by
  decide +kernel
theorem c736tlr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tlr.values = true := by
  decide +kernel
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2699326331096) c736tll c736tlr (by decide +kernel) c736tll_closed c736tlr_closed
theorem c736trl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trl.values = true := by
  decide +kernel
theorem c736trr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trr.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890400408707) c736trl c736trr (by decide +kernel) c736trl_closed c736trr_closed
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 2) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84303616829) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 704707297
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3ccf020c0b302c0cf0c10334c0c00c0c3003070cd
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 1984715297
noncomputable def c738tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3030ff0ffc000c33c3cf000c0c3003c03f0
noncomputable def c738tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf373c103370cd03070c133303cc3f303c1
noncomputable def c738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c738tll c738tlr
noncomputable def c738trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc333ccccf333c080333f34302cc0b033
noncomputable def c738trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfc03c30f0fcf3f3003f30f
noncomputable def c738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c738trl c738trr
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c738t⟩
theorem c738tll_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tll.values = true := by
  decide +kernel
theorem c738tlr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tlr.values = true := by
  decide +kernel
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c738tll c738tlr (by decide +kernel) c738tll_closed c738tlr_closed
theorem c738trl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738trl.values = true := by
  decide +kernel
theorem c738trr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738trr.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c738trl c738trr (by decide +kernel) c738trl_closed c738trr_closed
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 8384715297
noncomputable def c739tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30cf0c03330cccc00c30000c03030cc0c03c30
noncomputable def c739tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc0fcf00cfc03cf00c3c330f03c3c33cf0
noncomputable def c739tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c739tlll c739tllr
noncomputable def c739tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc303c0ccf030300c0ffc33ff03ffc3300c
noncomputable def c739tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3373fcc003073ccc0fc333f0ccc33333cc
noncomputable def c739tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c739tlrl c739tlrr
noncomputable def c739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c739tll c739tlr
noncomputable def c739trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcdccf340fcd33f34c3cd03334cccd00f3433cd
noncomputable def c739trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc3333ccccc033300c08c033330ccc333
noncomputable def c739trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c739trll c739trlr
noncomputable def c739trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fccccf330fccc0f30fccf3f33003cc0cf3
noncomputable def c739trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3ccccf30f3ccf0f3303cc30f03c3cc0cf
noncomputable def c739trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c739trrl c739trrr
noncomputable def c739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c739trl c739trr
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c739t⟩
theorem c739tlll_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tlll.values = true := by
  decide +kernel
theorem c739tllr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tllr.values = true := by
  decide +kernel
theorem c739tll_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c739tlll c739tllr (by decide +kernel) c739tlll_closed c739tllr_closed
theorem c739tlrl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tlrl.values = true := by
  decide +kernel
theorem c739tlrr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tlrr.values = true := by
  decide +kernel
theorem c739tlr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c739tlrl c739tlrr (by decide +kernel) c739tlrl_closed c739tlrr_closed
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c739tll c739tlr (by decide +kernel) c739tll_closed c739tlr_closed
theorem c739trll_closed : every (GhostNGram.checkLocal c739M c739S 2) c739trll.values = true := by
  decide +kernel
theorem c739trlr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739trlr.values = true := by
  decide +kernel
theorem c739trl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c739trll c739trlr (by decide +kernel) c739trll_closed c739trlr_closed
theorem c739trrl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739trrl.values = true := by
  decide +kernel
theorem c739trrr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739trrr.values = true := by
  decide +kernel
theorem c739trr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c739trrl c739trrr (by decide +kernel) c739trrl_closed c739trrr_closed
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c739trl c739trr (by decide +kernel) c739trl_closed c739trr_closed
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 2) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
