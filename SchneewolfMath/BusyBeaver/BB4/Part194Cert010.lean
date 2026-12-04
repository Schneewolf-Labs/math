import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c783M : Machine 4 := unpackMachine4 6165159217
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc40cf10cfc4cff0000c00f30303c000f1
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c3f0ff33003f00330f33403f203f3b03f3
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 2) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 6174759217
noncomputable def c784tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26c56e37de0fb1400277830e50009de03b15b8df780ec50009de000000000600000468918001d800276a26c50009de0
noncomputable def c784tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31f6013bea93cd804efaa6736013bea9fcd804efaa4003d1236150000000ca040005123281000e000d854076013bea9
noncomputable def c784tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4313604914656) c784tlll c784tllr
noncomputable def c784tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2739813b675000e04ee2c4079813b6753ce604ed9d7f3646fbea901d91befaa4f3646fbea99cd91befaa71f646fbea9
noncomputable def c784tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x194e0bf39c6fb675c7e71bed9d4f39c6fb675c7e604ed9d558f813b67501e71bed9d6739c6fb675
noncomputable def c784tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4344763364981) c784tlrl c784tlrr
noncomputable def c784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1479349092009) c784tll c784tlr
noncomputable def c784trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3df7d9b2fce69df66cb1f9a77d9b2563e9df66c8f39a77d9b200009dc6878003a77d9b201e69df66ca739a77d9b2
noncomputable def c784trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x62b0000120d8ac277dfba3b14000120f1f9df7d9b23ce77df66ca739df7d9b2fce77df66c958fdf7d9b2
noncomputable def c784trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32715037106) c784trll c784trlr
noncomputable def c784trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18ac2771bd3c394000309cec56e34c2762b004edd1e6c50000c270001b8d120c076000050f01d91a2543fec50000c27
noncomputable def c784trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfcd9b8dd5bcf366e3756f9cd9b8dd5bf1f6000956f3cd800255be736000956ffcd800255bd587000956f
noncomputable def c784trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2664263261279) c784trrl c784trrr
noncomputable def c784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970316248195) c784trl c784trr
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38163330) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x237d813bdc6fb8d13b8c6890013448c0018000), (unpackWindows 19 3 5 0xac7d8ac63f3fce739ccf3980f3561d8fb3f364e6c3cd803b30e57d8a9b1476280038000), c784t⟩
theorem c784tlll_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tlll.values = true := by
  decide +kernel
theorem c784tllr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tllr.values = true := by
  decide +kernel
theorem c784tll_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4313604914656) c784tlll c784tllr (by decide +kernel) c784tlll_closed c784tllr_closed
theorem c784tlrl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tlrl.values = true := by
  decide +kernel
theorem c784tlrr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tlrr.values = true := by
  decide +kernel
theorem c784tlr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4344763364981) c784tlrl c784tlrr (by decide +kernel) c784tlrl_closed c784tlrr_closed
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1479349092009) c784tll c784tlr (by decide +kernel) c784tll_closed c784tlr_closed
theorem c784trll_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trll.values = true := by
  decide +kernel
theorem c784trlr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trlr.values = true := by
  decide +kernel
theorem c784trl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32715037106) c784trll c784trlr (by decide +kernel) c784trll_closed c784trlr_closed
theorem c784trrl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trrl.values = true := by
  decide +kernel
theorem c784trrr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trrr.values = true := by
  decide +kernel
theorem c784trr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2664263261279) c784trrl c784trrr (by decide +kernel) c784trrl_closed c784trrr_closed
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970316248195) c784trl c784trr (by decide +kernel) c784trl_closed c784trr_closed
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 2) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38163330) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 6197159217
noncomputable def c785tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf1a8d854076013bea90000000ca0400046a3281000e000d8566c50009de0fb1400277800760009da8000000006000006e351803b140027782ce50009de0
noncomputable def c785tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55be04ed9d400000653829ce604ed9d7f39813b675b7e604ed9d4003813b8b101e604ed9d6df6013bea99cd804efaa7f36013bea9559c04efaa4f39813b675
noncomputable def c785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045288959657) c785tll c785tlr
noncomputable def c785trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62b0000120dcac000048355be9df66c98ab277dfba3b14000120e739a77d9b2fce69df66c8079a77d9b200009dc6a78003a77d9b23ce69df66cadf9a77d9b2
noncomputable def c785trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2df6000956f559c00255bcf36000956f9cd800255bff36000956fb394000309d8ab013b74701d9b8d543e6c50000c27fb14000309cec52771b57
noncomputable def c785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31675385103) c785trl c785trr
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88494978) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4ef71aa77100131a8c0018000), (unpackWindows 19 3 5 0xab7d8ab5bf3fce739ccf3980f3559d6fb3f364e6c3cd803b2ce57d8a9b1476280038000), c785t⟩
theorem c785tll_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tll.values = true := by
  decide +kernel
theorem c785tlr_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tlr.values = true := by
  decide +kernel
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045288959657) c785tll c785tlr (by decide +kernel) c785tll_closed c785tlr_closed
theorem c785trl_closed : every (GhostNGram.checkLocal c785M c785S 2) c785trl.values = true := by
  decide +kernel
theorem c785trr_closed : every (GhostNGram.checkLocal c785M c785S 2) c785trr.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31675385103) c785trl c785trr (by decide +kernel) c785trl_closed c785trr_closed
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 2) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88494978) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 6206759217
noncomputable def c786tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x76013bea93cd804efaa400380036150000000ca040005523281000f548d8566c50009de0fb1400277800760009da80000000060000046a91803b140027782ce50009de0
noncomputable def c786tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x194e080002465382fce604ed9d6df9813b675c5be04ed9d4079813b6753ce604ed9d7167013bea9fcd804efaa6df6013bea9000e04ee2c6739813b675
noncomputable def c786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2694556401321) c786tll c786tlr
noncomputable def c786trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x72b0000120c0006e35483562c9df7ee8ec5000048362b0000120ff39a77d9b2b7e69df66c8f39a77d9b2000e9df66c8079a77d9b29ce69df66cb16fa77d9b2
noncomputable def c786trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb7d800255bf167000956f3cd800255be736000956ffcd800255bcec56e35c27562c04edd1fec50000c2701d91aa543e6c50000c27b394000309d8ac2771b57
noncomputable def c786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31675385103) c786trl c786trr
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41360030) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x277b8d53b8c6a90013548c0018000), (unpackWindows 20 3 5 0xc5bec56158b5bf3fce739ccf3980f3c59d6fb3f364e6c3cd803b2ce57d8a9b1476280038000), c786t⟩
theorem c786tll_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tll.values = true := by
  decide +kernel
theorem c786tlr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlr.values = true := by
  decide +kernel
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2694556401321) c786tll c786tlr (by decide +kernel) c786tll_closed c786tlr_closed
theorem c786trl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trl.values = true := by
  decide +kernel
theorem c786trr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trr.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31675385103) c786trl c786trr (by decide +kernel) c786trl_closed c786trr_closed
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 2) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41360030) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 6209959217
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c03f3f23fcbff23337ccd00c00f1c3c43f2
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 7681959217
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f2003c0cd00c0c3003c4ccd
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 8965159237
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f203380f100c000c30c4ccd
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 8965159277
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00c83f203380f100c000c30c4ccd
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 8965159337
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f203380f100c000c30c4ccd
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 8965159377
noncomputable def c792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00c83f203380f100c000c30c4ccd
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  decide +kernel
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 8965159457
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f203380f100c003c30c4ccd
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 8965159477
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c003cc0f3c31
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc338ccef33bff20fcb3f23fc80ce
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 8965159537
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c0ce3f343f2c03c3f13cc40f10cf003003c003c30c4ccd
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 8965159557
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f203380f100c003c30c4ccd
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 9032359217
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0fc80ce000c00d00c0c3103c4ccd
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 9672359217
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3370cd3337c0dc034c0d03370f1f0c40f1c0c403030c003130c400d
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fc0cc00ff33b0ce3338033ffcb3f23fcbcf2c3c8cf20fc80ce
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 8971559217
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0fc800e0338ccd00c0c3103c4032
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 9038759217
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c8ccd3037c0df337c3103c703100c003130c70f1
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f333bccec00fff2033b3f2f3c83f23fcb0ce
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 9678759217
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd0334c0df0370cd03c4c31f0c403100c0c30c0c70f1
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00ff33b0ce333b033ffcb3f23fcbcf2c3c8cf20fc80ce
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 8981159217
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0fc80cec03c0f100c033030c4ccd
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 8987559217
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c3ce0fc80cec03cfcd3fc4ccd03c403030c4f3133c4332
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 9054759217
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c3030fc80cec03cccd03c43f130c403003c03f03cc4fcd
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 9374759217
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0338303c03cccd00c0c3103c43f2
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 10014759217
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0ccc3f2033b00f33340f10fc4c3100c00f03cc4fcd
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 8997159237
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c4ccdc3c7c3103c4cf1f333c0c333300c00c30303030c31
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec03f3fef3f83fe3ff80fec3f8ff20fcb3f2ffc8cfe
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 8997159277
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c0c0cf033c31
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc3f8cfef3fbff20fcb3f23fc80fe
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 8997159337
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f33343f203f8c3100c000c30300f1
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 8997159437
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f33343f203f8c3100c3c3030f00f1
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 8997159457
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fb00f0fc80fe33fbc3103c7c3c00c0c3c30c4ccd
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 8997159477
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec03c0fef0c83f233fbc3103c7c3c00c0c3c30c4ccd
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 8997159537
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c313cc4f3c00c03f030f00fc
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c0fe3334fcd0fcb00f
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 8997159577
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f203f80f100c0c3c30c4ccd
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 9064359217
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3037c0d33340f100c0c31f0c70f1
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f33fbcfec00c0fecfc8ff2ffcb0fe
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 9704359217
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd0334c0df0370cd03c4c31f0c403100c0c30c0c70f1
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00ff3fb0fe33fb033ffcb3f23fcbcf2c3c8cf20fc80fe
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 9003559217
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec03c0fe30fbc3e33f8ccdf0cbc3100c0c3103c43f2
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 9070759217
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fe000f00f0034ccd00c0c3103c43f2
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 9710759217
noncomputable def c819tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c703100c0c3000c4c31
noncomputable def c819tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8ccdf3340cdc034c0df0370cd
noncomputable def c819tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c819tll c819tlr
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f00f303f033f3f8033003f0feffc80fecfc8cf2f3c83f23fc8cfe
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c819t⟩
theorem c819tll_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tll.values = true := by
  decide +kernel
theorem c819tlr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tlr.values = true := by
  decide +kernel
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c819tll c819tlr (by decide +kernel) c819tll_closed c819tlr_closed
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 9013159217
noncomputable def c820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c3f203fb30f33340f10fc4c3100c03f03cc4fcd
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c820t⟩
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  decide +kernel
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 9016359217
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f0fc80fecc3c3f13334f3100c0c3103c4fcd
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 9019559217
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0fc80fe03c403030c4ccd
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 9406759217
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c0fe0f0f30f3f340f13334c3100c03303cc43f2
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 10046759217
noncomputable def c824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc3f203fb00f33340f10fc4c3100c03f03cc4fcd
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  decide +kernel
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 10245159237
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cccef338ff20fcb3f2ffc8c323337ccd03c4030c033c31c3c7c32
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 10245159277
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0f13337ccd30c7c3100c000cc0300f1
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f0ce333bcce3fcbff2f0c83f2cfc80ce
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 10245159337
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccce003c3f200c8c3203380cdf0c40f1c03003030c000c30c4ccd
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 10245159377
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30c83f233380f100c300cf0c4ccd
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 10245159437
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd00cb0cdc3c40cd3334c31f0c403c00c0c30c0f00f1
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00fc338ccef338ff2ffc83f230cbc32cfc80ce
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 10245159457
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0f13337ccd30c7c3100c003cc0f00f1
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc338ccef33bff20fcb3f23fc80ce
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 10245159477
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cccef338ff20fcb3f2ffc8c323337ccd03c4030c0f3c31c3c7c32
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 10245159537
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff1f3c43f103c73fcf0c4cf1c3f303c03f03f000c0cf03fc03fc
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfc03c3ce3f380cf0fc83323cc8fcd33343cd30c8cce
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 10245159557
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff103c4cf1f3c43fccff00fc00c303cc3f3c31
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3c3ce3f3b00f3cc83f23334fcd30c8cce
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 10312359217
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf3370f100c3c3103c700d
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fcce000fff20fcb3f23fc8cce
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 10952359217
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd00cb0cdc0340cd33340f1c3c4c3100c0c30f0c400d
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03fccec338cce00ccff2ffc83f230cbc32cfc80ce
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 10251559217
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbccd00c8c3203c70f100c0c31f0c4ccd
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f0ce333bcce003b00ecfc8ff2ffc80ce
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 10254759217
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f23338ccd00c3c3103c4c32
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 10261159237
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c7cf10fc430c00c00f00fc3c31
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf3f3b00fc33c3f23f34c323cc8cce
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 10261159257
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30c83f233380f100c030cf0c4ccd
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 10261159337
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3cc320fc8ccefcc40f100c030cf0c4ccd
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 10261159377
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3cccec03c3f200c8c3203380f13cc7f3130c40300cc030cf0c4ccd
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 10261159437
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33343cd3fc4cf1f3c7ff1fcc433cf0c4cf000c03303fc00f1
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cfc03f30fc33ccce0f38f3230c83320fc8fce
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 10261159457
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff13334cf1f3c4ff1f0c7f3100c03300cf00f1
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf33383ce30c8f320fc8fce
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 10261159537
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337cf10fc7ff1f0c7f3100c00f00cf00f1
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33ccce30c8f320fc8fce
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 10261159557
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3cc320fc8ccefcc40f100c033cf0c4ccd
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 10267559217
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcd00cbff1f3c4ff13337f3103c7c3100c0c313cc4cf1
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf3f3b00fcc3c0ce33383f20cc8f320c383ce
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 10334759217
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd3f343f103c7cf1ffc7c313cc43f000c00f030c7f31
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03c30fcc3ccce3f383f230c8f320338303
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 10654759217
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f00f0c3ccce0fc80ce0c0c03203c4ccd3cc403030c7c31fcc4c32
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 10974759217
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc83cd3f37ff1f3c4ff133340f13cc7f3130c403033c0ff0f0c4cf1
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfcc3f00f0c3c0cf3f38cce0f383f20cc8f320338333
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 11294759217
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcdf3c43f1ffc4f31fcc4c3100c00f0f0c40f1
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03c30fcc3ccce3f383f230c8f320338333
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 10277159237
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf334cf103c70f1f3c4cccf33300c00c3030f033c31
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb00f0ffb3fe3ffbff233fb3f2f0c83f23fcbcfe
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 10277159277
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0f13337ccd30c7c3100c0c0cf0300f1
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f0fe33fbcfe3fcbff2f0c83f2cfc80fe
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 10277159337
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfec03cccd30c83f2f033c3100c000c30300f1
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 10277159377
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfec03cc320fc8c3ef0c40f100c3c30f030ccd
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 10277159397
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0c40f10337c0c00c0c303030c31
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03c0fe30c83f200f8cfe
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 10277159437
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec03c3f230cbc3233f80f13337c3c00c3c30f0c7ccd
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 10277159457
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec03fc320fc8cfe03c4ccd00c3c3cf0c4c32
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 10277159477
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec03fc320fc8cfe03c4ccd00c3c3cf0c4c32
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 10277159537
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f3c4ffcfff3c3133f3cfc00c03f0f0f03fc
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3ccfe3ffb00f30c8f32ffc4ccd3f343f2
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 10277159557
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30c83f233f80f100c3c3cf0c4ccd
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 10277159577
noncomputable def c861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30c83f233f80f100c3c3cf0c4ccd
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c861t⟩
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  decide +kernel
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 10277159597
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf37ff13337cf103c4cf13fc7ffcf3f0ffcf0f003033c0ff033f3c31
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33f00f033cccf0ff833e33f8f3230c83320fc8ffe
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 10344359217
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf3370f100c3c3103c7c0d
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fcfec00fff20fcb3f23fc8cfe
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 10984359217
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd00cb0cdf0340cd33340f1c3c4c3100c0c30f0c4c0d
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03fcfec3f8cfec0ccff2ffc83f230cbc32cfc80fe
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 10283559217
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec03c3f2f0f8cfe3334c3200c3c3103c7c32
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 10990759217
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33c03ccfe30fbc3ef3fbc32f334c3203c4030f0c3c3133343f2
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 10293159237
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfec03cccd30c83f20f33c3100c000c03300f1
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 10293159257
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd33343cdffc43f13fc40cd33c7c3103c43cc00c03f030c7cf1
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033c00fc03f0cf0ff80fe33f8f3230c83320fc8ffe
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 10293159277
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f343f1ffc4ccdf0c40f100c03f00f33cf1
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf3ffb00fc33ccfe3cc83f203f83fe
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 10293159297
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcd0fc4ff1ffc40f133c43cc00c03f0f0c7cf1
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cf33f83fe0cc8f320fc8ffe
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 10293159337
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c7cf1ffc7c3100c03300f33f31
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33ccfe30c8f320fc8ffe
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 10293159377
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff13337cf10fc4ff1f0c40f100c03f00f30cf1
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cffec03f0cf0fc8cfe30c83323cc83fe
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 10293159437
noncomputable def c873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccfef3fbc323337ccd30c83f2
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c873t⟩
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tl.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tr.values = true := by
  decide +kernel
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 10293159457
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30c83f233f80f100c03fcf0c4ccd
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 10293159477
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30c83f233f80f100c03fcf0c4ccd
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 10293159497
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f37cf10fc7ff1f0c7f3100c00f00ff00f1
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f30fc33cccf33f8ffe3cc83f20cfb00f
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 10293159537
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf3c43f1ffc7c3100c03f00ff00f1
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33ccfe30c8f320fc8ffe
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 10293159557
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343f1ffc40f100c03fcf0c7cf1
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33ccfe30c8f320fc8ffe
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 10293159577
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f00fc33ccfe3cc83f23ff8fcdffc4ccd03c40300ff3c31f3c4c32
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 10296359217
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f34ff1ffc4ccd33c7cf100c3c3103c43f1
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cf33f83fe0cc8f320fc8ffe
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 10299559217
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f00fc33c3fe0fc8cfe3ff8c323334fcdf3c4030f0c40f1ffc4f32
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 10686759217
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f34c323fc7ff133340f133c7c3100c0330fcc7cf1
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf0ff8ffe3cc83f233f83c3
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 11326759217
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f343f13fc7ff103c4cf100c03f0f0c7cf1
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c3f3c03f0cf33f83fe0cc8f320fc8ffe
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 11592359217
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f0f38003300c0cd33340f100c303033c43f2
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 11595559217
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03c03c0ce0fc800e0f38cf13334c3100c303003c4032
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 11598759217
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff133340f133c43f1c3c03f000c303003c33f0
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0c0cf030fc83ce300f00f
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 11605159217
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1cfc00f133c733000c30300cc30f0
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33cc033f343f20f38f03
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 11611559217
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cf13fc73f000c3030c3c00f1
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cc030cc83f20f38f03
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 11614759217
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f1c3c03f000c303003c33f0
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf3c0f00fc33cc033f343f20f38303
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 11624359217
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0fc83fe300ccf100c303003c4ccd
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 11627559217
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3c4ccdf0c80f100c3030f0c4cf1
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc03f00cffe33fbcfe0ffbffe
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 11630759217
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf0c3f30f300c3fe000f00f33340f133c433000c3030ccc03f2
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 11637159217
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf10fc43f000c3030c3c33f0
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cc033f343f20ff8f03
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 11640359217
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc4cf10fc73f000c3030c3c00f1
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cc033f343f20ff8f03
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 11643559217
noncomputable def c895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f00fc33cc030fc83fe3c0cccd33c4ff1cfc0030c0c30f003c4fcd
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c895t⟩
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  decide +kernel
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 11733159217
noncomputable def c896tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1003c430f1cc3c43f30000c0333003cc33031
noncomputable def c896tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33430cd033343ff1cf3c433f1ccfc73ff1
noncomputable def c896tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c896tll c896tlr
noncomputable def c896trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfce3033803ce30f38cf3200cc8c33203cc803f2
noncomputable def c896trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c3cc30f03c3cc00f0c00c0c030f00c030f
noncomputable def c896tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c896trl c896trr
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c896t⟩
theorem c896tll_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tll.values = true := by
  decide +kernel
theorem c896tlr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tlr.values = true := by
  decide +kernel
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c896tll c896tlr (by decide +kernel) c896tll_closed c896tlr_closed
theorem c896trl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896trl.values = true := by
  decide +kernel
theorem c896trr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896trr.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c896trl c896trr (by decide +kernel) c896trl_closed c896trr_closed
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 11765159217
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00f00f3c300300fc8c0fe03c0c30cd03f373031000c033f0003c4c032
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 11905959237
noncomputable def c898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0fc8c0303c40300030ccd
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c898t⟩
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  decide +kernel
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 11905959257
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f000c0f20fcb00303340f1303400c00c0c3000c4ccd
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 11905959297
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c003300cccd00c000c03c43f2
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 11905959337
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0fc8c0303c40300030ccd
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 11905959357
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f000c0f20fcb00303340f1303400c00c0c3000c4ccd
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 11905959397
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c003300cccd00c000c03c43f2
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 11905959437
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03c3f2000cc0303c40cd00c0c3000f0ccd
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 11905959497
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0fc8c0303c403000f0ccd
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 11905959537
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cc033c0f30f3f343f1333403c00c00f003c43f2
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 11905959557
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0fc8c0303c403000f0ccd
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 11905959577
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00fc00c3f2000cc033334c0d033403c00c0c3003c40f2
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 11905959597
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3cc03030f00f03c4ccd00c033000f03f2
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 11989159217
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333400d3034f0d30c4f3100c033000c40f1
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3f303c30f00fc00cc030fc80ce000c303
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 12021159217
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcd03c8f0d0034c0d3334f3103c403100c03f030c43f1
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00fc30f3c3cc3c303cc0f00303f8003300cf03
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 12037159217
noncomputable def c912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0038c03333403003c43f2
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c912t⟩
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  decide +kernel
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 12053159217
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0038c03333403003c43f2
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 12085159217
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cc033c0f30f0fc8ccd3f340f100c00f00fc403e
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 12225959217
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0fc8c3303c4030f0c0ccd
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 12545959237
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f230cc0f100c000c0330ccd
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 12545959257
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3400d0c34ccd03300f100c00f00fc03f1
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf3ccc0f300ccc330ccc3f3
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 12545959297
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8ccd3f340f100c00f003303f1
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33f00f30ccf33003c30f
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 12545959337
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0fc8c33c03c0f100c03300330ccd
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 12545959357
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f340f23334c0d3c343cd03c40cc0cc4cf000c00f03fc03f1
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cfc03f30fc33cf33c3cc333c0ccc33cccf3f3
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 12545959397
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf3cccc330ccf00f3f343f133340cc00c00f003c43f2
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 12545959437
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f33343f230cc0fc00c3c3030f00f1
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 12545959457
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcd0fc8ccd3034f0d0f340fc03c4cf000c00f03fc03f1
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33f0f3cfcf33330cc3333ccf00f
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 12545959497
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333334fcd0fc80f100c00f003f03f1
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cf0fc33cc0f3ccc00fc03f30f
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 12545959537
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cc333ccf30f3f343f133340fc00c03f003c43f2
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 12545959557
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f30ccf33cc3cccd3f340f100c00fc0fc43f2
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 12545959577
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0fc8c3303c403003f0ccd
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 12545959597
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fccc333ccf00f3f343f133340fc00c03f003c43f2
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 12609959217
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00ccc33003cccd00c00f103343f2
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 12693159217
noncomputable def c930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0338c33c03cccd00c033003c43f2
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c930t⟩
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  decide +kernel
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 12725159217
noncomputable def c931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cc333ccf30f0fc8ccd3f340f100c03f00fc40fe
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c931t⟩
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  decide +kernel
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 14081959217
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f3fc83f2cfcbff233340cdc3340f100c0c30c3c7ccd
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 15365159237
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33b03fffcb3f23fc80cef3370f13334c3100c000c03c43f2
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 15365159277
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f033b0ce3fc83f2cfcbff2f3370f13334c3100c000c03c4032
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 15365159337
noncomputable def c935tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f30003333000c30300cc0f30
noncomputable def c935tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334cf1f3c40f1c330c313cc70f1
noncomputable def c935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c935tll c935tlr
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cfffcecf38fce00ff0ceffc80cecfc8ccdf3343f23fc83ce
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c935t⟩
theorem c935tll_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tll.values = true := by
  decide +kernel
theorem c935tlr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tlr.values = true := by
  decide +kernel
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c935tll c935tlr (by decide +kernel) c935tll_closed c935tlr_closed
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 15365159377
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc0cec338ff20fcb3f2ffc80323337ccd03c40300030c31c3c7032
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 15365159437
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c40cdc334c3100c0c3000f00f1
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0ce00ffff20fcb3f23fc80ce
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 15365159457
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33b03fffcb3f23fc80cef3370f13334c3100c003c03c43f2
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 15365159477
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c003cc0f3c31
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc338ccef33bff20fcb3f23fc80ce
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 15365159557
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33b03fffcb3f23fc80cef3370f13334c3100c003c03c43f2
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 15432359217
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc338003ffcb3f23fc80cef33400d33340f100c0c31c3c43f2
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 16072359217
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00340cdc3340f100c0c3030c70f1
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc33803300ffff20fcb3f23fc80ce
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 15371559217
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f033b0ceffcb3f23fc800e00c8ccdf3340f100c0c31c3c43f2
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 15374759217
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f0338ff2ffcb0ce0fc8ccdf3340f100c0c31c3c73f2
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 15381159217
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc43ff1cf3c40cf10f3c433f10c3c73031003c40f30000c033300fcc330f1
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfccf3f00cfccfce300fcc33f30f38c0ce00f383ccd0c3340ccd00fc80fce
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 2) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 15387559217
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf334fff10c3343ff1ccfc4f3f1cffc4fcf13c3c43cf1003c40030cc0c43f310c3c433f1
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3f0ff38c03f03f3803ce0cf38cfce3033803f203c380f3200cc833320fcc80cce
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 2) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 2) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 2) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 15454759217
noncomputable def c947tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf10fc33f000c00f0c3c0c31
noncomputable def c947tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f334fcdff34c0dcfc4ff1ffc4ccd
noncomputable def c947tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c947tll c947tlr
noncomputable def c947trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfceff3b003c3383ce3fcbff2033b3ce
noncomputable def c947trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33f3c0ff03c0ff33f
noncomputable def c947tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c947trl c947trr
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c947t⟩
theorem c947tll_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tll.values = true := by
  decide +kernel
theorem c947tlr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tlr.values = true := by
  decide +kernel
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c947tll c947tlr (by decide +kernel) c947tll_closed c947tlr_closed
theorem c947trl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947trl.values = true := by
  decide +kernel
theorem c947trr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947trr.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c947trl c947trr (by decide +kernel) c947trl_closed c947trr_closed
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 16094759217
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd0f373cd33340cdc337ccdc3c4c3103c4cf000c0c30f3c0c0d
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0fffccf3333ccc03fc0cc0cec338ff20fcb3f2ffc8333
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 15397159237
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4ccd03c70f133c4cccf33300c00c30303030c31
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec0fc3fecff8ffeffc80fe0fcb3f23fcb0fe
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 15397159277
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f03fb0fe3fc83f2cfcbff2f3370f13334c3100c0c0c03c7032
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 15397159337
noncomputable def c951tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc030c0cf033c3000c303030c000c
noncomputable def c951tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13cc40f1c3c7ccc3c33f0c3330c31
noncomputable def c951tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c951tll c951tlr
noncomputable def c951trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfecfc8ff2ffcbccd03370cd33343f2
noncomputable def c951trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cffffe0ffb3fe3ff803f
noncomputable def c951tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c951trl c951trr
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c951t⟩
theorem c951tll_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tll.values = true := by
  decide +kernel
theorem c951tlr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tlr.values = true := by
  decide +kernel
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c951tll c951tlr (by decide +kernel) c951tll_closed c951tlr_closed
theorem c951trl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951trl.values = true := by
  decide +kernel
theorem c951trr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951trr.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c951trl c951trr (by decide +kernel) c951trl_closed c951trr_closed
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
