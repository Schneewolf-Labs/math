import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c159M : Machine 4 := unpackMachine4 4906313217
noncomputable def c159tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x34bcce9d9c026ad3a767035ab4e9d9c022f33a767020cc8009998000000006000004e8f1800116002666004b4e9d9c0
noncomputable def c159tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb41804ce9949ad53b3d59d6b54ecf56400253b3d590000000c80400051e3201000804ce8b404d53b3d59
noncomputable def c159tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2254000740800) c159tlll c159tllr
noncomputable def c159tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x80001638045800030283320000c0ad0653b3a6501174ece9949a5d3b3a65d6974ece99730653b3a65
noncomputable def c159tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd2f204ce14b5ad4e9d5ce22f204ce14804d4e9d5cecc180003298045a674cbe0117d9d32f89ad4e9d5ce
noncomputable def c159tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 619246990) c159tlrl c159tlrr
noncomputable def c159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3506305186405) c159tll c159tlr
noncomputable def c159trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd69699d33da0ccd3b3852269699d33d88bcd3b3852012d4ece1489ab53b3852d6ad4ece14b4bcd3b3852
noncomputable def c159trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x99d1e4c8b30000483664c000120ed067674cf6cc1899d33d89a5f674cf6d697d9d33db3067674cf6
noncomputable def c159trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3094027390198) c159trll c159trlr
noncomputable def c159trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25a1d9d3acd7982674eb3666099d3acc9682674eb30135d9d2cbc9ad7674b2fd6b5d9d2cbf5682674eb3
noncomputable def c159trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x66613a7593f5684e9d64f5e613a7593d998000964f5e61d9d3acd9987674eb35e60002593c9684e9d64f
noncomputable def c159trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3670173765299) c159trrl c159trrr
noncomputable def c159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 661080879) c159trl c159trr
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2253919565906) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9d3bd9d133a53b302673a3c0048000), (unpackWindows 20 3 5 0xd6b44d6804d4199d2f245e75ab1356012cccc17986ad025a19832d066b4b2696022c0020000), c159t⟩
theorem c159tlll_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tlll.values = true := by
  decide +kernel
theorem c159tllr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tllr.values = true := by
  decide +kernel
theorem c159tll_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2254000740800) c159tlll c159tllr (by decide +kernel) c159tlll_closed c159tllr_closed
theorem c159tlrl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tlrl.values = true := by
  decide +kernel
theorem c159tlrr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tlrr.values = true := by
  decide +kernel
theorem c159tlr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 619246990) c159tlrl c159tlrr (by decide +kernel) c159tlrl_closed c159tlrr_closed
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3506305186405) c159tll c159tlr (by decide +kernel) c159tll_closed c159tlr_closed
theorem c159trll_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trll.values = true := by
  decide +kernel
theorem c159trlr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trlr.values = true := by
  decide +kernel
theorem c159trl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3094027390198) c159trll c159trlr (by decide +kernel) c159trll_closed c159trlr_closed
theorem c159trrl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trrl.values = true := by
  decide +kernel
theorem c159trrr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trrr.values = true := by
  decide +kernel
theorem c159trr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3670173765299) c159trrl c159trrr (by decide +kernel) c159trrl_closed c159trrr_closed
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 661080879) c159trl c159trr (by decide +kernel) c159trl_closed c159trr_closed
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2253919565906) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 6186313217
noncomputable def c160tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x74b7495d585a222dd2575616810b7495d585a0000e257561687523895d585a0e2dd2575616888b7400095c60e2dd0002571874b7400095c60010b000257180000000000c0000005d84430010b7400095c60000425756168
noncomputable def c160tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x21561384400040095d82d0000184431005d48c00026178000000003100400005d584e1188b75585585a0e2dd5615616874b75585585a1d48e5615616800011585585a0000e5615616810b75585585a1d4a256156168
noncomputable def c160tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 515267854950760) c160tlll c160tllr
noncomputable def c160tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x2dd2d756161d5288b5d58587500e2d756161d5288b0095d8750042d756161d5238b5d58587548e2c025761d4010b0095d87500e2c025761d4000085584e3900001756138e4b7525d584e392dd4a156138e4b74b0095d875
noncomputable def c160tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xb74b00001d264a22c00007498000400000b0e74b740000180a22dd000006020001176112c38b7525d584e892dd4a15613a24b74b8558587500e2e156161d5238b855858754a22e156161d4010b00000602
noncomputable def c160tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1148993427573) c160tlrl c160tlrr
noncomputable def c160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 201562825187889) c160tll c160tlr
noncomputable def c160trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x7528800092e18000e25754b8674b7400092d78b74b85585d5638b7400092d7842dd0095d26200e2e15617559238b5d585d562dd2d75617558b74b0095dd5600e2c02577559238b0095dd5600e2d75617559238b85585d56
noncomputable def c160trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3895d868bdd48e25761a2f752300000789d231e000009030000095d8444c000425761a2f10b180000240ce2dd56154b8674b7558552e18000e56154b8638b7495d52e19d2dd25754b867523958552e18b74600000903
noncomputable def c160trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 515181955599238) c160trll c160trlr
noncomputable def c160trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x2dd480009317c011a0095d56388b75585868bce2dd56161a2f74b75585868bdd4a256161a2f75239585868bc000456161a2f00039585868be22dd25761a2f38b7495d868bdd2dd25761a2f7528895d868bc42dd56161a2f
noncomputable def c160trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xb75a855855634a26a1561558c039a855855634a2697561558c011a8558556348e6a1561558c039a5d58556348e697561558d289a0095d56348e680257558cb75a0095d563004697561558cb75a5d585563
noncomputable def c160trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3959969666403) c160trrl c160trrr
noncomputable def c160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73517583702575) c160trl c160trr
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1147384765766) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x215615d58495d80095d5855257557611000240000), (unpackWindows 16 3 6 0x7528a22dd74b74e2dd10b74b75275238000e75231288b2dd2d238b00e2c010b000100000), c160t⟩
theorem c160tlll_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlll.values = true := by
  decide +kernel
theorem c160tllr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tllr.values = true := by
  decide +kernel
theorem c160tll_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 515267854950760) c160tlll c160tllr (by decide +kernel) c160tlll_closed c160tllr_closed
theorem c160tlrl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlrl.values = true := by
  decide +kernel
theorem c160tlrr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlrr.values = true := by
  decide +kernel
theorem c160tlr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1148993427573) c160tlrl c160tlrr (by decide +kernel) c160tlrl_closed c160tlrr_closed
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 201562825187889) c160tll c160tlr (by decide +kernel) c160tll_closed c160tlr_closed
theorem c160trll_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trll.values = true := by
  decide +kernel
theorem c160trlr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trlr.values = true := by
  decide +kernel
theorem c160trl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 515181955599238) c160trll c160trlr (by decide +kernel) c160trll_closed c160trlr_closed
theorem c160trrl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trrl.values = true := by
  decide +kernel
theorem c160trrr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trrr.values = true := by
  decide +kernel
theorem c160trr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3959969666403) c160trrl c160trrr (by decide +kernel) c160trrl_closed c160trrr_closed
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73517583702575) c160trl c160trr (by decide +kernel) c160trl_closed c160trr_closed
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1147384765766) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 8746313217
noncomputable def c161tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c0ff300c3c0fc30000c0f030030c0f330
noncomputable def c161tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf04fff000304f3f00f3c0fcf00cfc03ff0
noncomputable def c161tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3312) c161tlll c161tllr
noncomputable def c161tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00830023c0080fcd0f33403cd0cf343fcd
noncomputable def c161tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff08fcc23cf08ff020cc08f3020fc08f0c2
noncomputable def c161tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64514) c161tlrl c161tlrr
noncomputable def c161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c161tll c161tlr
noncomputable def c161trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc00fe033f8333e0c0f80c3e0f0f83f3e
noncomputable def c161trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cccf33f3ccfc333330cfcc3330ccc0f33
noncomputable def c161trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c161trll c161trlr
noncomputable def c161trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3f3fcccff0f3fcf0ff0c3c0f0ff033fcc0ff3fcfc00ff0fccccf3f33ccc3f333fcc030f
noncomputable def c161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c161trl c161trr
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c161t⟩
theorem c161tlll_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tlll.values = true := by
  decide +kernel
theorem c161tllr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tllr.values = true := by
  decide +kernel
theorem c161tll_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3312) c161tlll c161tllr (by decide +kernel) c161tlll_closed c161tllr_closed
theorem c161tlrl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tlrl.values = true := by
  decide +kernel
theorem c161tlrr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tlrr.values = true := by
  decide +kernel
theorem c161tlr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64514) c161tlrl c161tlrr (by decide +kernel) c161tlrl_closed c161tlrr_closed
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c161tll c161tlr (by decide +kernel) c161tll_closed c161tlr_closed
theorem c161trll_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trll.values = true := by
  decide +kernel
theorem c161trlr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trlr.values = true := by
  decide +kernel
theorem c161trl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c161trll c161trlr (by decide +kernel) c161trll_closed c161trlr_closed
theorem c161trr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trr.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c161trl c161trr (by decide +kernel) c161trl_closed c161trr_closed
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 2) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
