import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c462M : Machine 4 := unpackMachine4 3584759537
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x19200954b7d00648955f5cb525cc00024f5500000955f646400000000c5010064800002c3522d000001b25820480000140522d00002556c3e04800001404648b00955f400000000000c0001920002552c0001802557d20c3dc00000501
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x649700954c7f1922c0009415c00062557d267000180003485cf82000001217820800000485d730f00001c272d06c0000240d730f000160721922c0000240cf8200001604a0000157d91808c3e00001604a8208000058128c3e000001217
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3229186) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x955f0095400090000c0000), (unpackWindows 11 3 6 0x208203e080c3e01925c019248b41730f49730648b000180000), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3229186) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 3584759557
noncomputable def c463tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c4c031003c40031000c000fcc03f30031
noncomputable def c463tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3030800c2c030800fdc0fc4c3f1000f700fd
noncomputable def c463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c463tll c463tlr
noncomputable def c463trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cccfc20ff080fc200f0b03c230f0b0fc2
noncomputable def c463trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3c03cfc0f3c00cfc003cc00f0c03f00cf
noncomputable def c463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c463trl c463trr
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c463t⟩
theorem c463tll_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tll.values = true := by
  decide +kernel
theorem c463tlr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tlr.values = true := by
  decide +kernel
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c463tll c463tlr (by decide +kernel) c463tll_closed c463tlr_closed
theorem c463trl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trl.values = true := by
  decide +kernel
theorem c463trr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trr.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c463trl c463trr (by decide +kernel) c463trl_closed c463trr_closed
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 3584759577
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08c3303c403003f003d
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 3584759597
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6530200019994c09cba00096c500011ccca04067000058d019c98e5736d670000281a3680000a0406700098ac0000000060000026399986d9c0000a040000003281
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc04c72ecce58131a67000c000dc5c00347337175d1a000289e8db00007176dac0001c5d7468005b526dac0016cead6b0005b3a3396000120ed6b0000717
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2807566457658) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x131cc733026200240018000), (unpackWindows 9 3 5 0x5ad66dad46d9cba00ce5d1a672c0030000), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2807566457658) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 3731959217
noncomputable def c466tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4331ccc40f13cc003100c0330ccc3031
noncomputable def c466tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b0fd0ff73fd0cf733dcfc403dc0f40fd
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c466tll c466tlr
noncomputable def c466trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcf3ce30ccf33033b0ce0f0b3c23f083ce
noncomputable def c466trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f0cf333c3cfcc3cf0fc03cc0f0c3c0cf
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c466t⟩
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tll.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tlr.values = true := by
  decide +kernel
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466trl.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466trr.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 3763959217
noncomputable def c467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c4ff000c03f0cfc0031
noncomputable def c467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3083fdcff40fd3fc403dc0f70fd
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c467tll c467tlr
noncomputable def c467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3f83fecff8fc233083c2cf080fe
noncomputable def c467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c467t⟩
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tll.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tlr.values = true := by
  decide +kernel
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trl.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trr.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 2624799277
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f08003030c03d00c000c03c4002
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 2624799477
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf030cfc2c00f0c30f0803d30080f100c003cc3c73c2
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 2755999217
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00380c300f403003c43c2
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 3843847217
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0xe033c03003c43c2
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 3911047217
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e000c00f00080c200c003103c43c2
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 3975047217
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e000c00f00080c200c003103c43c2
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 4039047217
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e000c00f00080c200c003103c43c2
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 4103047217
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e000c00f00080c200c003103c43c2
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 4231047217
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e000c00f00080c200c003103c43c2
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 4295047217
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e000c00f00080c200c003103c43c2
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 4359047217
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e000c00f00080c200c003103c43c2
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 4423047217
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e000c00f00080c200c003103c43c2
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 4551063217
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc00d033403100c0c3003c4002
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 4551071217
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc0cd000803100c0c3003c40c2
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 4551079217
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc0cd000803100c0c3003c40c2
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 4551095217
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c000f0033c030e00f08000e000cc0002033c400cd000c400300c0c00330003c400c2
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 2) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 4551103217
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0003c030f000380cc200f0800330000800f1003340031000c0303000cc400c2
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 4551119217
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x800d03343cd3fc003100c0c3033c00f1
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ccc00f033c3ce0f0800e0338033
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 4551143217
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0008c3d00f703d03f7c3103c403100c0c3030c70f1
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf3338033003c00e033b3c2c3083c23f0b0ce
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 4551151217
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c3080fdc3f4002c0c40f100c0c3000c70f1
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c00fc03c0cf0038c0e0f0b3c23f08033
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 4551159217
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b0fd000b00203c70f100c0c3000c40fd
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf003cc0f033c00e0f0b3c23f08033
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 4551175217
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43f100f40fd0fc003100c0c3003c00f1
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033c0ce03083c200383ce
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 4551183217
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200f40fd0ff40f100c0c3000c43f1
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce0f0800e0338033
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 4551191217
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc0fd000803100c0c3003c40c2
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 4615055217
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0ce0f0800e00cc00d0008c3100c003103c40c2
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 4615095217
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0ce0f0800e00cc00d0008c3100c003103c40c2
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 4615175217
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43f100f40fd00c4c3100c00f00fc00f1
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033c0ce03083c200383ce
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 4679047217
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc308c02030b0f100c003103c4002
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033c033cf08fc2003b033
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 4743047217
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00ccc33f0cc0c20f080f100c0031000800e
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 4871055217
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c000f0033c00ce03f08000e000cc00c2000340002003c40030003c0003100fc403c2
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 4935047217
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e00cc00f00080c200c003103c43c2
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 4999047217
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e00cc00f00080c200c003103c43c2
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 5063047217
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0033c03f3000cc00f303fcc00c200f0800f1000c0003100008000e
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 3914247217
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0038003000803003c43c2
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 3978247217
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e000c00f00080c200c003103c43c2
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 4554263217
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc00d033403100c0c3003c4002
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 4554271217
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0800e00cc0cd00c0c3003c4002
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 4554279217
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e00cc00f033400200c0c3003c43c2
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 4554295217
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30800cd0000800f1000c0303000cc00cf1
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c030f0033c003300f08000e00c38000f
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 2) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 4554303217
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c00cf000cc03c200038000f0030800cd000080331000c03030003c40cc2
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 4554319217
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c333033c3ce00380ce00cc00203343cd3fc003030c0cf003c43c2
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 4554343217
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x230f40fdc3f40f100c0c30f0c70f1
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c033033f00ecf08fc20038cce
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 4554351217
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c033033c00ecf08fc2303b002c3f4002c3c403030c00f103f43c2
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 4554359217
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cc0f033c00ecf08fc200cf002c3f4002c3c403030c00f103f43c2
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 4554375217
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f3800e033803300083f103f43f000c0c3003c43c2
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 4554383217
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3ce00380ce00cc0fd00080f100c0c300fc43c2
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 4554391217
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0800e00cc0fd00c0c3003c4002
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 4618247217
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00380ce00cc00200c0c3103c43c2
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 3917447217
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc0cf0f0803003c400e
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 3981447217
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e000c00f00080c200c003103c43c2
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 4557463217
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc00d033403100c0c3003c4002
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 4557471217
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e00cc0cd00c0c3003c43c2
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 4557479217
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e00cc00f033400200c0c3003c43c2
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 4557503217
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c00cf000cc03c200038000f0030800cd000080331000c03030003c40cc2
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 2) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 4557519217
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80cd0f34ff000c0c3033c00f1
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03300380ce0f38333
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 4557543217
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x230f40fdc3f40f100c0c30f0c70f1
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033cccecf08fc20038033
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 4557551217
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc0cc0cf3038fc200380330f080fdc3f40f100c0c30c3c73c2
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 4557559217
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf303c0cf003b3c23f08033c0080fdc3f40f100c0c30c3c43c2
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 4557575217
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0f3800e033803300083f103f43f000c0c3003c43c2
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 4557583217
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cc0ce0f3800f0f080fd00080f100c0c300fc400e
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 4557591217
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e00cc0fd00c0c3003c43c2
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 4621447217
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0ce00cc00f00083c200c0c3103c400e
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 3859847217
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0xe033c03003c43c2
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 3927047217
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e000c00f00080c200c003103c43c2
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 3991047217
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e000c00f00080c200c003103c43c2
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 4567063217
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc00d033403100c0c3003c4002
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 4567071217
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc0cd000803100c0c3003c40c2
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 4567079217
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc0cd000803100c0c3003c40c2
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 4567103217
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0003c030f000380cc200f0800330000800f1003340031000c0303000cc400c2
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 2) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 4567119217
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd000c400f10033433f0000c030300c3c03ff0
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf00ccc0f330003c000e0000800c200f080033
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 2) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 4567143217
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f430f10c0f4033d3c0c40f31000c03030000c400f1
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c00330003c0f0f0003830ce003080cc200f0803ce
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 4567151217
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02030b0fdc0f40fd00080f1c3c403100c0c30c0c403d
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfc0cc00fc03c00e303b3c233083c23f08033
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 4567159217
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300203080fdc3f4002c0c40f100c0c3000c70f1
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c00fc03cc0f3f0800e33083c2cf08033
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 4567175217
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3080cc203fc400fd00008033103cc403f0000c03030000c400f1
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf00c3c0f0f0033c0fce000cc00ce03f08000e00f38000f
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 2) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 4567183217
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc200fc400fd000080331000c03030000c400f1
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0003c030f0033c00ce00f080fc2000380033
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 2) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 4567191217
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc0fd000803100c0c3003c40c2
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 4631047217
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0003c030f0033803c20003800330030800f1000083031000c0003100cc40cc2
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 4695047217
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308c02030b0c203c70f100c0031c0c4002
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf003f00f033c033cf08fc2003b033
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 4759047217
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00ccc33f0cc0c20f080f100c0031000800e
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 3930247217
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0038003000803003c43c2
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 3994247217
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e000c00f00080c200c003103c43c2
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 4570263217
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc00d033403100c0c3003c4002
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 4570271217
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0800e00cc0cd00c0c3003c4002
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 4570279217
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e00cc00f033400200c0c3003c43c2
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 4570295217
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33403cd0ffc000f1033c430f00f3c00330000c0303003cc033f0
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333c003300ccc0f3300038030e000080c0200f080f0e
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 4570303217
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c00cf000cc03c200038000f0030800cd000080331000c03030003c40cc2
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 4570319217
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c033303ccc000e0000803c2000cc03cd003c400cd0cfc000300c0c030f00ffc00fcd
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 4570343217
noncomputable def c555tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf031fc0c43cf00cfc03ff00ccc03f30000c030300f0c030f0
noncomputable def c555tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c4f0f1fc3c4fcf13fcc7ff31ff0c4f331fccc400f1
noncomputable def c555tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c555tlll c555tllr
noncomputable def c555tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333d3ccf43c3d3f0f7fc3d0c0f4f03dfcfc4fff1fffc7f03d
noncomputable def c555tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3f7f0fd033f43cfd003f430fd0fcf4ff3dffcf4f0fd
noncomputable def c555tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c555tlrl c555tlrr
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c555tll c555tlr
noncomputable def c555trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0200f08fffdffff40002fcff40ffd00ff433fd3cff43ffd
noncomputable def c555trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc3bfc0e00c38330e030383c0e0c038f00efc038fc0e
noncomputable def c555trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c555trll c555trlr
noncomputable def c555trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcce0cf3bf0ce0f338fcceffc3830ce03c383f0e3fc38f0ce
noncomputable def c555trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c033303ccc00cffff380033fcf383fce3ff380c33
noncomputable def c555trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c555trrl c555trrr
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c555t⟩
theorem c555tlll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlll.values = true := by
  decide +kernel
theorem c555tllr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tllr.values = true := by
  decide +kernel
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c555tlll c555tllr (by decide +kernel) c555tlll_closed c555tllr_closed
theorem c555tlrl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlrl.values = true := by
  decide +kernel
theorem c555tlrr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlrr.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c555tlrl c555tlrr (by decide +kernel) c555tlrl_closed c555tlrr_closed
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trll.values = true := by
  decide +kernel
theorem c555trlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trlr.values = true := by
  decide +kernel
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c555trll c555trlr (by decide +kernel) c555trll_closed c555trlr_closed
theorem c555trrl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trrl.values = true := by
  decide +kernel
theorem c555trrr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trrr.values = true := by
  decide +kernel
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c555trrl c555trrr (by decide +kernel) c555trrl_closed c555trrr_closed
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 4570351217
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e303803303f400200c0c3003c43c2
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 4570359217
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cc0f033c00ecf08fc200cf002c3f4002c3c403030c00f103f43c2
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 4570391217
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0800e00cc0fd00c0c3003c4002
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 3933447217
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc0cf0f0803003c400e
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 3997447217
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e000c00f00080c200c003103c43c2
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 4573463217
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc00d033403100c0c3003c4002
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 4573471217
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e00cc0cd00c0c3003c43c2
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 4573479217
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e00cc00f033400200c0c3003c43c2
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 4573495217
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c3c2003830e3cc00f100c0c300cc00cd
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 4573503217
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c00cf000cc03c200038000f0030800cd000080331000c03030003c40cc2
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 4573519217
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ccc0cf0f3800e03380330f340f10334cf000c0c303fc03c2
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 4573543217
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf003c30f33383c200380330008c3d03f7c3100c0c3003c40c2
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 4573551217
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c00e303803303f400200c0c3003c43c2
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 4573559217
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cc0f033c0333f0800ec0cc3c2c3f7002c3c403030c00f103f73c2
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 4573575217
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f10fc43f000c0c3033c0ff0
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c333033c3ce0f0800e0338033
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 4573583217
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c333033c3ce00380ce00cc3fd0fc40fd3fc003030c0cf003c43c2
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 4573591217
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e00cc0fd00c0c3003c43c2
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 4637447217
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c03303383ce0cccff10f080f100c0c3133c400e
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 3875855237
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c200f80f100c0c3000300cd
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 3875855337
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c200f80f100c0c3000300cd
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 3875855437
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c200f80f100c0c3000f00cd
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 3875855457
noncomputable def c577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf33fbcfe00f80cd0f080fef0c7c3c30c403c00c0c3030f00f1
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c577t⟩
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  decide +kernel
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 3875855537
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f00fc33f03f000c0c3003c003c
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03f83fe033c3c203c43f1033403e
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 3875855557
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c200f80f100c0c3000f00cd
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 3939863217
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c00d033403100c0c3003c4002
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 4003863217
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c00d033403100c0c3003c4002
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 4067863217
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c00d033403100c0c3003c4002
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 4131863217
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c00d033403100c0c3003c4002
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 4259863217
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c00d033403100c0c3003c4002
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 4323863217
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c00d033403100c0c3003c4002
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 4387863217
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c00d033403100c0c3003c4002
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 4451863217
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c00d033403100c0c3003c4002
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 4579863217
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c200cc00d033403100c0c3003c4002
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 4707863217
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080cdc33400203c70f100c0c3000c400d
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f033003c0cf3f0803ec3083c2cf08033
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 4771863217
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0cc00f00cc3c200f8c33000800d033403100c0c3003c40c2
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 4963863217
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c200cc00d033403100c0c3003c4002
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 5027863217
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c200cc00d033403100c0c3003c4002
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 5091863217
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c0ff30003c00f3000f8003300fcc00c2003340002003c400300c0c000310003403c2
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 2) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 3875871217
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f0803e03c403030c00cd
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 3939879217
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e000c00f033400200c0c3003c43c2
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 4003879217
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e000c0cd000803100c0c3003c40c2
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 4067879217
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e000c00f033400200c0c3003c43c2
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 4131879217
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e000c00f033400200c0c3003c43c2
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 4259879217
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e000c00f033400200c0c3003c43c2
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 4323879217
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e000c0cd000803100c0c3003c40c2
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 4387879217
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e000c00f033400200c0c3003c43c2
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 4451879217
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e000c00f033400200c0c3003c43c2
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 4579879217
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e00cc00f033400200c0c3003c43c2
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 4707879217
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300b0cd000b0f100c0c3003c40cd
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033c033cf08fc200fb033
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 4771879217
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00ccc33f0cc0020f080f100c0c30033403e
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 4963879217
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e00cc00f033400200c0c3003c43c2
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 5027879217
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c200f8033033400200c0c3003c40c2
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 5091879217
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0033c03f3000cc00f303fcc000200f0800f1000c0303000334003e
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 2) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 3875895217
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10f3c033f00ffc00f30000c0303000cc030f0
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf00cf80f3e0033c03c20033403cd03f34003e
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 3939903217
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c00cf0000c03c2000f8000f0030800cd000080331000c03030003c40cc2
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 4003903217
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0003c030f000f80cc200f0800030000800f1003340031000c0303000cc400c2
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 4067903217
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c00cf0000c03c2000f8000f0030800cd000080331000c03030003c40cc2
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 4131903217
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c00cf0000c03c2000f8000f0030800cd000080331000c03030003c40cc2
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 2) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 4259903217
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c00cf0000c03c2000f8000f0030800cd000080331000c03030003c40cc2
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 4323903217
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0003c030f000f80cc200f0800030000800f1003340031000c0303000cc400c2
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 2) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 4387903217
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c00cf0000c03c2000f8000f0030800cd000080331000c03030003c40cc2
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 4451903217
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c00cf0000c03c2000f8000f0030800cd000080331000c03030003c40cc2
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 4579903217
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c00cf000cc03c2000f8000f0030800cd000080331000c03030003c40cc2
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 2) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 4707903217
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00800020c00800f1000c0303000cc400cd
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c000f00c3c00330330803c2000f8c033
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 4771903217
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330800020030800f1000c0303000cc400cd
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c000f00c3cf033000f800330c0cff033
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 4963903217
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c00cf000cc03c2000f8000f0030800cd000080331000c03030003c40cc2
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 5027903217
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c00cf000cc03c2000f8000f0030800cd000080331000c03030003c40cc2
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 5091903217
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330800020030800f1000c0303000cc400cd
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c000f00c3c03f3000f80033003cc0ff3
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 1 3 2 0x0), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 4003911217
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf030c00f00f80c20f08003000800d033403100c0c3003c4302
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 4067911217
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e030c0cd00c0c3003c4302
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 4131911217
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f8003030c0020c080f100c0c3003343c2
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 4259911217
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33403cd0ffc000f1033c430f00f3c00330000c0303003cc033f0
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0ccf0330c03c303f0c033e03cf803c200c080f02000f800c3
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 4323911217
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0800cd000080331000c03030000c400f1
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c000f00c3c00030330803c2000f800c3
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 2) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 4387911217
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e030c0cd00c0c3003c4302
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 4451911217
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30200f340fcd003343ff0003c40ccd0f3c03f300c3c03c30000c030300ccc033f0
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf03f0c00cf0330c0f030030c03c30300c0f3e0000c0c3e00f08003e00cf80303
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 4643911217
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c200f80f330340cd00c0c3003c4302
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 4771911217
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc083c20c0b3023c080cdc3340f100c0c30c3c7002
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c0f3c3ccc0f00ccc333f0bfc200fbc33
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 5027911217
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e03cc0cd00c0c3003c4302
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 5091911217
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30033c003e003cc03f3003340302000c03030003c403c2
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 4003919217
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e0c0c0cd00c0c3003c43c2
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 4067919217
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f80030c0c00203080f100c0c3003343c2
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 4131919217
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf000c303030c0020f080f100c0c30033403e
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 4259919217
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c400cd0f3c033f00ffc033300fcc00c30000c030300f0c030f0
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333c0f3e00c0c0f03000f80c3e00f340fcd00f08033e
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 4323919217
noncomputable def c639tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x318700089d9019c000e8b4d8700089d9b61c0022765d66000899900000000600ce580001800000000ca040000e9a999
noncomputable def c639tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1b0044f0eb1870000b22c3ac044f0c8067000058e75980000c08000006530200014d4cc0ad870000b22
noncomputable def c639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27649313241) c639tll c639tlr
noncomputable def c639trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30eb000060f019c01d2daacc30000403c3ac000100c0030e13c3a3630044f0ead8c0113c3ac630044f0e8d870003b42
noncomputable def c639trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x33ac000e14c06c007074f000c3a69d3ed8c000874f000c01d34edd6c000874f36300021d3f18c000874f
noncomputable def c639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805320471) c639trl c639trr
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2021856984122) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x74d007400e000200018000), (unpackWindows 13 3 5 0x6318b6306c61d6c00d8c3ad8c3ad871b0e019ceb300030000), c639t⟩
theorem c639tll_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tll.values = true := by
  decide +kernel
theorem c639tlr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tlr.values = true := by
  decide +kernel
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27649313241) c639tll c639tlr (by decide +kernel) c639tll_closed c639tlr_closed
theorem c639trl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639trl.values = true := by
  decide +kernel
theorem c639trr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639trr.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805320471) c639trl c639trr (by decide +kernel) c639trl_closed c639trr_closed
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2021856984122) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 4387919217
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf00f08003e00c0c00cd000c03030003c40c02
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 4451919217
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3340ccd0cfc03ff0003c43f300c3c03c30000c030300ccc03cf0
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0ccf0300c030303c0c033e03cf8003e03f3403c2030f80003
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 4579919217
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc00cf000f80fcd00f080333003343ff0003c430f0000c030300cfc003cd
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 4707919217
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0b3c23008cc2f3080cdc3340f100c0c30c3c4002
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cf33fccf00fc0cc333ff0803e00cf333
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 4771919217
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0803e0f0b3c23f080cdc3340f100c0c30c3c7002
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33ccf3f3cfc0fccccf3330cfc330ccff33
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 4963919217
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd0ffc000f1033c43cf0000c030300c3c033f0
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf00ccc0f330033c033e03f3403c2000f80f3e
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 5027919217
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c00cf00ccc003e000cc000f0330800020030800f1000c030300033403c2
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 5091919217
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3400f10033403cd0f3c033f0000c030300c3c03ff0
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c03f303fcc00cf00ccc0f33000f8033e03cf80cf3
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 3875935237
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf133300f1c3c700c00c303030c0c0c
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf0ffb3fe033cfc2c3f43c2cf0803e
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 3875935337
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f43c200f8c0c00c0c3000300f1
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 3875935357
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f43c200f80f100c0c30303003d
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 3875935377
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c200f80f100c0c3030300fd
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 3875935437
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80cf33f7cfd0f0bc3c03c7c3000c0c3030f00fd
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 3875935457
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f80cf0f0803e33fbc3103c4c3c00c0c30f0f00fd
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 3875935537
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfc0ff0c3c00c0c300fc00fc
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3fe033c03e0fc40fd0f080fe
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 3875935557
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c200f80f100c0c3030f00fd
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 3875935577
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e03f80f100c0c3030f00fd
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 3875935597
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c200f80f100c0c3030f00fd
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 3875943237
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f40fd33c40f1c3c7cf1f333c0c3330c3000c3030c033c31
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33cffe0ffb3fefff803e33f8fc20f0b3c2ff0bcfe
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 3875943337
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe033c3c230f40fd00fbc0cf0c400c00c0c3030300f1
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 3875943357
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe033c0fd0f0803ef0c40f100c0c30f030c3d
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 3875943377
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c4c3df0f7c0c00c0c30f0c3c31
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccfef3f8c3ef3f43c200fbc3e
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 3875943437
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccfef3f83c233f7cfd00fbc3d03c4c3df0f003030c3c30f0c40fd
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 3875943457
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f80cf0f0803e33f80f130f7c3c00c0c30f0c40fd
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 3875943537
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4cfc0ff0ffc30f3c3c00c0c300fc00fc
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccfe0ff80cf0f0803e0fc4c3d03f40fe
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 3875943557
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf33fbcfe0f08cfdf3f403ef0f40f130f7c3c00c0c30f0c40fd
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 3875943577
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe033c0fd0f0803ef0c40f100c0c30f0f0c3d
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 3875943597
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f7c3100c0c30f0f00f1
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0cfc33f03ecf08fc200f8cfe
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 3875951217
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80cf0f0803e30f80fd33f7c3000c0c3003c7cfd
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 3939959217
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf303c0cf00fb3c23f08003c0080fdc3f40f100c0c30c3c43c2
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 4003959217
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b0fd000b00203c70f100c0c3000c40fd
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf003cc0f033c03e0f0b3c23f08003
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 4067959217
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cc0f033c03ecf08fc2000f002c3f4002c3c403030c00f103f43c2
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 4131959217
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf303c0cf00fb3c23f08003c0080fdc3f40f100c0c30c3c43c2
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 4323959217
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300203080fdc3f4002c0c40f100c0c3000c70f1
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c00fc03cc0f3f0803e33083c2cf08003
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 4387959217
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cc0f033c03ecf08fc2000f002c3f4002c3c403030c00f103f43c2
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 4451959217
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf08002c0083c2c3c40fd00c0c3003c70fd
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc03cc0f033cc0300f8003c00c00f
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 4579959217
noncomputable def c676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf303c0cf00fb3c23f08033c0080fdc3f40f100c0c30c3c43c2
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c676t⟩
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  decide +kernel
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 4707959217
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300b0fdc00b0f100c0c3003c40fd
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033c033cf08fc200fb033
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 4771959217
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2c3f70020f0b0f100c0c3003c40fd
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033cc33ff0803e00cfc33
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 4963959217
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf303c0cf00fb3c23f08033c0080fdc3f40f100c0c30c3c43c2
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 5027959217
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c3f4002c00b0f100c0c3003c40fd
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf003cc0f033c03e0f0b3c23f08033
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 3875975237
noncomputable def c681tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c3fc000cc0303f000c303030c33f0
noncomputable def c681tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c73ccc330ccc0f30fcc
noncomputable def c681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c681tll c681tlr
noncomputable def c681trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0b3fd0f0b0fdcfc4ff103f43fd
noncomputable def c681trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f3fe00f80fe0ff80cf
noncomputable def c681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c681trl c681trr
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c681t⟩
theorem c681tll_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tll.values = true := by
  decide +kernel
theorem c681tlr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tlr.values = true := by
  decide +kernel
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c681tll c681tlr (by decide +kernel) c681tll_closed c681tlr_closed
theorem c681trl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681trl.values = true := by
  decide +kernel
theorem c681trr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681trr.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c681trl c681trr (by decide +kernel) c681trl_closed c681trr_closed
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 3875975257
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3ade66400036b79990000000ca04ce5812d854339694b6151cb8000048d339694a5b00ce580096c0339604a5b000030075bb800000000600ce58000180000c96d6ee0ce58003854
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x30eb774f000cdaddd3c06725b55de019c000163806700755de000c000dc5dcb825294b500000194c09cb800094b5019c04b6ab4067252daad72e004a52d400056f3302
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27648866989) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xdadc75ba5b500ea94b4096a529025200240018000), (unpackWindows 4 3 5 0x19c672c0030000), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27648866989) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 3875975277
noncomputable def c683tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3312000dd312e480735b8331335cd6e12e4cd735b8000c01ceac00034d73ab000000000600cc480001804b920000600cc480735b8
noncomputable def c683tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x189700039a5000039d62640002e758990198000e6952e4ae6b74c331239add312e48e6b74c3312b9add300000003281
noncomputable def c683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298288097100) c683tll c683tlr
noncomputable def c683trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x625c0001238000006530200013ac4c08066000048e0198b9ae6958972e6b9a5019839ae6958970e6b9a5725c39ae695c972e6b9a5
noncomputable def c683trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32e75647019935cd3580030003617000c39d591dc974d734ae625c01cd2b9c9700734ae625d35cd2b806600734d6
noncomputable def c683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1964679103630) c683trl c683trr
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1964679117221) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5cea39d66b980735cd639ac0018000), (unpackWindows 7 3 5 0xe4b989700cc4b9266240030000), c683t⟩
theorem c683tll_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tll.values = true := by
  decide +kernel
theorem c683tlr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tlr.values = true := by
  decide +kernel
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298288097100) c683tll c683tlr (by decide +kernel) c683tll_closed c683tlr_closed
theorem c683trl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trl.values = true := by
  decide +kernel
theorem c683trr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trr.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1964679103630) c683trl c683trr (by decide +kernel) c683trl_closed c683trr_closed
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1964679117221) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 3875975337
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c333000c303030c33c03f000c0c303cc0ff0
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c33e03f83fe0ff43c203c43f103f403e
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 3875975357
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f300f13030f0c3330cf00fc0f3000c0c3003c0ff0
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c33e03f83fe0ff43c200f433d03f403e
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 3875975377
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13030ccc3f303f000c0c3033c0ff0
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03f83fe033c03e03f43fd0f0833e
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
