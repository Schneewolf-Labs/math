import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def c1095M : Machine 4 := unpackMachine4 6259845367
noncomputable def c1095tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x331303c4cfcc0ff3000310c330c3cc000000cc03033033cc
noncomputable def c1095tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303e3c0f83f020c3083cc20ffc4300230fc433f133fc43302
noncomputable def c1095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1095tll c1095tlr
noncomputable def c1095trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30033300ccf3fecfff8fffecf3f8fcfe03cfb30fe3c3fb33fe
noncomputable def c1095trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3ccff33003cc30fc0fccc3f3303cf0cf3333cf0ff3
noncomputable def c1095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1095trl c1095trr
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1095t⟩
theorem c1095tll_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tll.values = true := by
  decide +kernel
theorem c1095tlr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tlr.values = true := by
  decide +kernel
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1095tll c1095tlr (by decide +kernel) c1095tll_closed c1095tlr_closed
theorem c1095trl_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095trl.values = true := by
  decide +kernel
theorem c1095trr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095trr.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1095trl c1095trr (by decide +kernel) c1095trl_closed c1095trr_closed
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 10099845367
noncomputable def c1096tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c4fccff300313333ccc00000c003303cc
noncomputable def c1096tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3023c0bff1300bc02f3c43f13cc7f3133c4ff1
noncomputable def c1096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1096tll c1096tlr
noncomputable def c1096trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe3ff8f3efcf8cfeff0bc3e330bcc23f0833e
noncomputable def c1096trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfc3cc3f3c0cf33303cf3f3
noncomputable def c1096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1096trl c1096trr
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1096t⟩
theorem c1096tll_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tll.values = true := by
  decide +kernel
theorem c1096tlr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tlr.values = true := by
  decide +kernel
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1096tll c1096tlr (by decide +kernel) c1096tll_closed c1096tlr_closed
theorem c1096trl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096trl.values = true := by
  decide +kernel
theorem c1096trr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096trr.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1096trl c1096trr (by decide +kernel) c1096trl_closed c1096trr_closed
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 11379845367
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3308fc23fc4c023c080310cc4ccc00000c03f30cf1
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcfcf00fcc3f033cccfcfe0cfbf3efffb0f3
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 22899845367
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3308fc23fc4c023c080310cc4ccc00000c03f30cf1
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffcfcf03fccff033cccfcfe0cfbf3efffb0f3
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 24179845367
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3308fc23fc4c023c080310cc4ccc00000c03f30cf1
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffcfcf03fccff033cccfcfe0cfbf3efffb0f3
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 2419845387
noncomputable def c1100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30ff0f8c02330b033ccc70310cc4ccc00000c000c4cf1
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1100t⟩
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  decide +kernel
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 3699845387
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0230f8ff133c43f13008fcc00c4ccc00000cc0f300f1
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcc30f0ccf333c3ccffefff8cfe3cfbf3ef3fb033
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 4979845387
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00830f1033c400020333000310000000cc0c33000f1
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f300cc03330003c333e03308303e3c0f80033
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 6259845387
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3e30083f13fc4f0203c4fcc00c4ccc00000cc0f30cf1
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f30c3f0f3cccc0f30fcfffec0cfcfefcf8cfe3ff8333
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 8819845387
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08ff130080310000ccc3f30cf1
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f0f3cfcf033fcfbcfefffb333
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 10099845387
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08ff130080310000ccc3f30cf1
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f0f3cfcf033fcfbcfefffb333
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 11379845387
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08c3e3fc4002300803103c4ccc00000cc3f30cf1
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f30c3c333cccf0f3fff80333cfbf3ef3fb033
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 12659845387
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0230f8cf13fc4c023f3003100000cc33300f1
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f30c3c333cccf0f3fff80333cfbf3ef3fb033
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 16499845387
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffc3ec0cccf10000ccc00c4c02
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 17779845387
noncomputable def c1109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33ff0fb033c0fccf130080310000cccc0c4cc2
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1109t⟩
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  decide +kernel
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 22899845387
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0230f8cf13fc4c023f3003100000cc33300f1
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff333c3cf3f3fffb0333cfbf3ef3f8333
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 24179845387
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc23fc4c023c080310000ccc3f30cf1
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc3cf3f300ff033fcfbcfefffb333
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 25459845387
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0230f8ff133c43f13008fcc00c4ccc00000cc0f300f1
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f30cfc0f30ccf333c3ccffefff8cfe3cfbf3ef3fb033
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 1139973427
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033300bc3e30f4cf1f3c7c3df3f00fc33f0c3c0003c00f0f0031
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 1139989427
noncomputable def c1114t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f8c0333c0f430023c0f803fc000c4f03c00003f0000c3f030f1
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1114t⟩
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114t.values = true := by
  decide +kernel
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 11379845487
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f00f303fc3e00f8c3ec0ccc020cc4cf133f000003000fc00c4cc2
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 12659845487
noncomputable def c1116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0fc0cfc3e00cc00f30080f133c4cfc00000fc00c4c3e
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1116t⟩
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  decide +kernel
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 24179845487
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08cf13008cc20ff003100003c033f0331
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc3fccffcfff03f33f83fec0cfc3f
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 25459845487
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f33ffb033f0ffc3e0fc4c0200c400033f03fc33c4cfe
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 4979845527
noncomputable def c1119tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9cd40cc756000280198cc9aac0066330b350331d5801540cb74e0b350015d3800000000400000663110000000cc62527350015d38
noncomputable def c1119tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1660aea6a4059e63a9a92ce798ea6a6739e63a9a99aac002666400280099a99cd40057560000000228100011888a04002e5ba9a9
noncomputable def c1119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770141412696) c1119tll c1119tlr
noncomputable def c1119trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1660cb55a8aa700196c69a9c0002b9a6ab0000ae6000b98c54280598000ca69ce60aea6a66ab0000302000a00014295698000ca6
noncomputable def c1119trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27350000b572cd40066cdc05503317479cd40065d1d56300004839ce60cc55a8b39801556a9ce600555a80550000483
noncomputable def c1119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771352630634) c1119trl c1119trr
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771352144297) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xc8015066398c41968000), (unpackWindows 9 3 5 0x4d569ce659cc059ce6a2cd402a80028000), c1119t⟩
theorem c1119tll_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tll.values = true := by
  decide +kernel
theorem c1119tlr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tlr.values = true := by
  decide +kernel
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770141412696) c1119tll c1119tlr (by decide +kernel) c1119tll_closed c1119tlr_closed
theorem c1119trl_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119trl.values = true := by
  decide +kernel
theorem c1119trr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119trr.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771352630634) c1119trl c1119trr (by decide +kernel) c1119trl_closed c1119trr_closed
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771352144297) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 6259845527
noncomputable def c1120tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2e8500136dc2a14004db71e8500136dcba1409b68a0a85026da287a1409b68a000280136bcbbd009b68a0af4026da287bd009b68a0000026d694000000004000004dad100015009b68a1174026da28
noncomputable def c1120tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef44db4ba9015136d2ea4af44db4ba97a2f36d1e85177cdb47a12a2f36d1e86e8bcdb47a17bdf36d1e84057cdb47a12bdf36d1e8400280077a100000008a0400035a2281000b36d1e86ef7cdb47a1
noncomputable def c1120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1143803557596) c1120tll c1120tlr
noncomputable def c1120trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1177826d4527bde09b514aef7826d452015e09b51490ab800099e52ae0002678af7826d452000b36b50290a50007bc1000a0001029e850007bc145d136d2ea4a850007bc1ba14001ef04057800099e
noncomputable def c1120trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xba14000213d0a5000084f2a14004d4deef4001353745d0004d4dde85000084f2bd0004d4dd4a80000383015009b54dc05400003837a2e09b514ae8b826d45242a00000e0def40013537
noncomputable def c1120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724644058194) c1120trl c1120trr
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3226675661737) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2609b66d68000), (unpackWindows 19 3 5 0x1745de8b951745df77bdef795ef015e852ae853d0a2a148ba2ef43de82bd002a00028000), c1120t⟩
theorem c1120tll_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tll.values = true := by
  decide +kernel
theorem c1120tlr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlr.values = true := by
  decide +kernel
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1143803557596) c1120tll c1120tlr (by decide +kernel) c1120tll_closed c1120tlr_closed
theorem c1120trl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trl.values = true := by
  decide +kernel
theorem c1120trr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trr.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724644058194) c1120trl c1120trr (by decide +kernel) c1120trl_closed c1120trr_closed
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3226675661737) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 10099845527
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf31fcc7c3100c4c310cc43fc3ff0cfc00003c0f3f3ffc
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cff0fb033c03fcc23f0bc02f3c4c02330bfc2
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 11379845527
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc023c0833133c4ff10ff0ffc00003c033f0031
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f3f3c03f0cffffb0333f0bc3ef3fb0f3
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 22899845527
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff100c433133c43fc00003c033f0ffc
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0cf03fc3ffcfe3308fc2f0fbffe
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 24179845527
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0fff0f8cc23f0b03333c40310cc4cfc00003c00ff0c02
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 1139861547
noncomputable def c1125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3cd300bc3e33c400d0000cfc00c40cd
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1125t⟩
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  decide +kernel
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 1139893547
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0233c4ff10f34ffc000030033f0031
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cfffef0fbf3ef3fb033
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 1139909547
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0cc0f333f8302f0f8ffe0f34cf10fc43fc0000cfc00c4c02
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 1139917547
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc023c08ff133c43f10f34ffc00c4cfc00000fc0ff00f1
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f3c0cc333cccfcfe3ffbf3ef0f8f3e33fbffe
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 1139941547
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4cf1f3c40310000cfcf3f3c31
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc02f0fbffdf3f43fd3ff4c02
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 1139997547
noncomputable def c1130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30330fcccfe300bc3e3ff8cf10fc43fc0000cfc00c43fd
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1130t⟩
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  decide +kernel
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 2419845567
noncomputable def c1131tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8f6df1978000a006df53dee801b7d447980002fb0a8c001b5bc00000000403de600001000001b7c4402a8c001b5bc
noncomputable def c1131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa00010280543e32af94550f8cabe7dee8007aa100000008a040003e22281000a001ea851ef0002eb1
noncomputable def c1131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2924719577464) c1131tll c1131tlr
noncomputable def c1131trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x54036bf62aa3c005fcc8a8aedf144aaa2bb7c512bdda8000d9e000bb7c5028000036f896016a0003678a8f0017f32
noncomputable def c1131trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x47bc000197c054036fc4745500dbf11ca8f001b62f47bc0dbe3d80540000383f7500000e0ea8f001b62f
noncomputable def c1131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1190783270754) c1131trl c1131trr
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4255909938186) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x37b7c41b78000), (unpackWindows 10 3 5 0x11ef551e2a3def76a8a9515455002a00028000), c1131t⟩
theorem c1131tll_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tll.values = true := by
  decide +kernel
theorem c1131tlr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tlr.values = true := by
  decide +kernel
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2924719577464) c1131tll c1131tlr (by decide +kernel) c1131tll_closed c1131tlr_closed
theorem c1131trl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131trl.values = true := by
  decide +kernel
theorem c1131trr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131trr.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1190783270754) c1131trl c1131trr (by decide +kernel) c1131trl_closed c1131trr_closed
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4255909938186) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 4979845567
noncomputable def c1132tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x228100011988a04b550017e605554005f982b550017e60000a006e352aac001b8d4000000004000006e33100aabc005f8e0055036de60
noncomputable def c1132tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b5502fcaf9aab00000c0ab5a82fcaa92d540bf2be555502fcaf9aaaa0bf2aa4b5a82fcaa9000a0026aa4002edbcaa9016a0bf2aa555a82fcaa9
noncomputable def c1132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932388960921) c1132tll c1132tlr
noncomputable def c1132trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2aac0000bee016a0db55c95550371f62ad540dc7d895e70000bee562a0003698aac001b6c6000bb8cd4280000371996016a0003698b550371f62
noncomputable def c1132trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad54000317eaaf001b74701540dc713d5550000c5f560c000120c05500004832d6a005d5c955a8017572ad6a005d5c8b55001bc37
noncomputable def c1132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931986363762) c1132trl c1132trr
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089930) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xd8017dc660dc41b68000), (unpackWindows 13 3 5 0x555eaab15ad555a96b5aaaa02d6b552aaa2d5402a80028000), c1132t⟩
theorem c1132tll_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tll.values = true := by
  decide +kernel
theorem c1132tlr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tlr.values = true := by
  decide +kernel
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932388960921) c1132tll c1132tlr (by decide +kernel) c1132tll_closed c1132tlr_closed
theorem c1132trl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132trl.values = true := by
  decide +kernel
theorem c1132trr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132trr.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931986363762) c1132trl c1132trr (by decide +kernel) c1132trl_closed c1132trr_closed
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089930) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 6259845567
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1620002a78002d5af40a00000ab5e5b1850007bc94494001ef265850007bc9000a000102800035e2281c6140055b70000000228144940055b700000000100000156bc40000280156c496140055b7000280078a1
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc614000255d12500009579614000255f18c001553744b000554de58c001553701500ab64ff0a9000038301500000e0e4a9000038396300ab70ab0ab8000a9e2a240ab70a912c02adc2ac6300ab70a8a890015537
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519937845918) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2b56bc1568000), (unpackWindows 10 3 5 0x318c4b1844b0544b1854b0a449402a00028000), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519937845918) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 10099845567
noncomputable def c1134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3008cf1f3c4f31f0c4331fcc40313ff3ffcf3f00000f00cfc0ff0c31
noncomputable def c1134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfc03fffec0cc0cf0ffbfc2f0f83c2330bcc23f08ffe
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1134t⟩
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tl.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tr.values = true := by
  decide +kernel
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 11379845567
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf023308cf13fc4c023ff003100003c033f0331
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f3f3c03f0cffffb033f0fbcfe0ffb0f3
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 17779845567
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30020cf08003103cc430f10c3f0c3fc000000fc0303f0cffc
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc033303fcc3ff00ffb33fecc0f8f03ecc3fb3ffe
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 22899845567
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020cc4cf13fc4ffc00003c033f0031
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0cf03fc3fc3fe3f0bc3ef3fbffe
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 24179845567
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0ff8fc2f0fb033300833133c4cfc00003c000c4cc2
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 2419845587
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cf3ffbc3e33fb0330fc403133c4cfc00000fc0ff0c02
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 6259845587
noncomputable def c1140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0203c4cf10fc43fc00000fc33f0031
noncomputable def c1140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c033f0f8cfe3ffb033
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1140t⟩
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  decide +kernel
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 8819845587
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0233c4ff13008ffc000030033f0031
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f0f3cfcf033fcfbcfefffb333
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 11379845587
noncomputable def c1142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf03cc3f33ffbc3e33fb0333008cf10fc43fc0000cfc00c4302
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1142t⟩
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  decide +kernel
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 12659845587
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0230f8ff133c43f13008ffc00c4cfc00000fc0ff00f1
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f30f3f0f30ccf3330fccffefff8cfe3cfbf3ef3fb033
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 15219845587
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ec0cccf10000cfc00c4c02
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 17779845587
noncomputable def c1145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30ffcffef0f8cfec0cccf10fc43fc0000cfc00c4c02
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1145t⟩
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  decide +kernel
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 22899845587
noncomputable def c1146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30ffcffef0f8cfec0cccf10fc43fc0000cfc00c4c02
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1146t⟩
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  decide +kernel
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 24179845587
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ec0cc0ff33c4c020000cfc00c43c2
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 25459845587
noncomputable def c1148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30ffcffef0f8cfec0cccf10fc43fc0000cfc00c4c02
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1148t⟩
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  decide +kernel
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 1143093247
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcd3008ccd3fc40cd0f340f133c430c000030000c43f1
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f3fffb033cccccfef3f8f3e30fbc3efcf8ffe
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 1143093287
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3008f0233343cd3f34cf10fc430c000030000c4ff1
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf33303cf0f33ffbffefcf8cfef3fb033
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 1143093327
noncomputable def c1151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008ccd3f34cf1000030c00c4ff1
noncomputable def c1151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cfffef0fbf3ef3fb033
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1151t⟩
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tl.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tr.values = true := by
  decide +kernel
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 1143093347
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008ccd3f34cf1000030c00c4ff1
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cfffef0fbf3ef3fb033
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 1143093367
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x8c020334ccd3f340f133c430c000030000c4ff1
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f3c0cc333cccfcfefff8f3e30fbc3efcf8033
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 1143093387
noncomputable def c1154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd3008ff10334ccd00c40f100003000c30cf1
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3cfcc033c0cf333fcfbcfe30fbc3e3cfbffe
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1154t⟩
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 1143093427
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ff10c34ccd0cf00310000cc03f00cf1
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3cfcfe3c0bc3efcfbffe
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 1143093447
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc02f0f8cf1000033c00c4ccd
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 1143093487
noncomputable def c1157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008ccd0f34fcd00c4cf100003000cf0ff1
noncomputable def c1157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf0f333cf3f3fffb033f0fbf3ef3fb333
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1157t⟩
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tl.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tr.values = true := by
  decide +kernel
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 1143093547
noncomputable def c1158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd3008ff10334ccd00c40f100003000cf0cf1
noncomputable def c1158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f3fcfbcfe30fbc3e3cfbffe
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1158t⟩
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tl.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tr.values = true := by
  decide +kernel
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 1143093587
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd3008ff133343cd00c4cf100003000cf03f1
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3cfcf033cccc0f3f3f8ffef0fbf3e33fbffe
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 1143101207
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008ccd3f34ff1000003133c430d
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cfffef0fbf3ef3fb033
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 2423117207
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30ff0f8c02330b03333c4331ccc403100000c0c0c4ccd
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 8823117207
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08fcd3008ff1000003133c4ccd
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f0f3cfcf033fcfbcfefffb333
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 21623117207
noncomputable def c1163tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c433103c4fc000000c03300031
noncomputable def c1163tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08f023308fcd0c340cd3334c02
noncomputable def c1163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1163tll c1163tlr
noncomputable def c1163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3ff03fc3cf3f30cfc33300cf033f3fbc3e3cfbf3efffb333
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1163t⟩
theorem c1163tll_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tll.values = true := by
  decide +kernel
theorem c1163tlr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tlr.values = true := by
  decide +kernel
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1163tll c1163tlr (by decide +kernel) c1163tll_closed c1163tlr_closed
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  decide +kernel
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 1143173227
noncomputable def c1164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cccfd300bc3e0f30031000000c0330cf1
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1164t⟩
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  decide +kernel
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 1143173327
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc023fc4cfd3ff403100003000f30cf1
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cfffef0fbf3ef3fb033
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 1143173427
noncomputable def c1166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc0003c0030f0cfc
noncomputable def c1166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3f4c02f0fbc3d33c7cf130f4cfd
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1166t⟩
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  decide +kernel
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 1143173447
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc02f0f8cf100003fc00c4cfd
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 8823197207
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0233f4ffd3008cf1000030000c4ff1
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f0f3cfcf033fcfbcfefffb333
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 21623197207
noncomputable def c1169tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc433133c4fc00000cc00f00031
noncomputable def c1169tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08f023308ffd0cf4cfd0ff4c02
noncomputable def c1169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1169tll c1169tlr
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f0fcf3f3ccfc0f3c0cf3333ffbf3e33fbcfefffb0f3
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1169t⟩
theorem c1169tll_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tll.values = true := by
  decide +kernel
theorem c1169tlr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tlr.values = true := by
  decide +kernel
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1169tll c1169tlr (by decide +kernel) c1169tll_closed c1169tlr_closed
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 2426245327
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c083c233c4ff130080cc0f3000c00003000c30031
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cfcccf0f3cfccffefffbcfefcf8cfe0ffb033
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 2426245387
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e30fbc3e3c08ff130083c203c43cc00c430c000000c0330cf1
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cfc3cc333cccf3f300ccffefffbcfe03f8cfe0ffb033
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 2426245527
noncomputable def c1172tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3100f00fc0ff03c000000c0c3033c0
noncomputable def c1172tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330bcf1300bf310cc73313cc4cf1
noncomputable def c1172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1172tll c1172tlr
noncomputable def c1172trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3fbfc20f0b3c23f0bc3e
noncomputable def c1172trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f3ffbffec0cc0cf
noncomputable def c1172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1172trl c1172trr
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1172t⟩
theorem c1172tll_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tll.values = true := by
  decide +kernel
theorem c1172tlr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tlr.values = true := by
  decide +kernel
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1172tll c1172tlr (by decide +kernel) c1172tll_closed c1172tlr_closed
theorem c1172trl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172trl.values = true := by
  decide +kernel
theorem c1172trr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172trr.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1172trl c1172trr (by decide +kernel) c1172trl_closed c1172trr_closed
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 2426245587
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c233c43f130083fc000003c03f0031
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033f03333f83fe3ff80f3
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 3706293207
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c083c203343cd3008ff10034031000030033c430d
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cfcccf0f3cfccffefffbcfefcf8cfe0ffb033
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 3706373207
noncomputable def c1175tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333100c70310cc43c000000c0c3033c0
noncomputable def c1175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33083fd300803dfcc4cf1f3c40fd
noncomputable def c1175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1175tll c1175tlr
noncomputable def c1175trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3fbfc20f0b3c23f0bc3e
noncomputable def c1175trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f3ffbffec0cc0cf
noncomputable def c1175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1175trl c1175trr
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1175t⟩
theorem c1175tll_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tll.values = true := by
  decide +kernel
theorem c1175tlr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tlr.values = true := by
  decide +kernel
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1175tll c1175tlr (by decide +kernel) c1175tll_closed c1175tlr_closed
theorem c1175trl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175trl.values = true := by
  decide +kernel
theorem c1175trr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175trr.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1175trl c1175trr (by decide +kernel) c1175trl_closed c1175trr_closed
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 8826245207
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8f020f0bc3e33c4ff1000030000c4c02
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f0f3cfcc0cffffb033f3f83fe3ffb333
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 12666245207
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfbf3e0f08c3ef0f8ff130080f1000003133c4f02
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cfcccf0f3cfcfffec0cc3fe33fbcfe3ff8333
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 15226245227
noncomputable def c1178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc33300c00030000030c0c
noncomputable def c1178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7c3133c7031cf30fcc00c4c31
noncomputable def c1178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1178tll c1178tlr
noncomputable def c1178trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fbc3e33f8fc2f0083c2cf0bfc2
noncomputable def c1178trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff033cff8ffefff80ff
noncomputable def c1178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1178trl c1178trr
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1178t⟩
theorem c1178tll_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tll.values = true := by
  decide +kernel
theorem c1178tlr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tlr.values = true := by
  decide +kernel
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1178tll c1178tlr (by decide +kernel) c1178tll_closed c1178tlr_closed
theorem c1178trl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178trl.values = true := by
  decide +kernel
theorem c1178trr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178trr.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1178trl c1178trr (by decide +kernel) c1178trl_closed c1178trr_closed
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 15226245327
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf020f08ff100c4cf13008f0c3330c0c000000c0c30fcc
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ffcccf0f3cfccffefffbcfefcf8cfe0ffb033
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 15226245467
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0233c7cf13008ffc0000c3c33f0031
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffffb03303fc3fef0f8cfef3f8ffe
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 15226245567
noncomputable def c1181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffc0cc0ff33fbc3e03f83fe300803133c4cfc0000c3c3ff03c2
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1181t⟩
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  decide +kernel
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 15226245587
noncomputable def c1182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0ffbc3e33fb033300803133c4cfc0000c3c3ff03c2
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1182t⟩
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  decide +kernel
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 21626293207
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3e0f08fc23c0830d3008cc233c40310cc43c00000cc03f00ff1
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffccff3f3c0fc0ffcccfffec0cc3fe33fbcfe3ffb0f3
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 21626317207
noncomputable def c1184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff10cc40f133c4fc00000cc00f00031
noncomputable def c1184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0f83c23008f023308fc2
noncomputable def c1184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1184tll c1184tlr
noncomputable def c1184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfffe00cc3fe03f8cfef3f8ffe
noncomputable def c1184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33fc3cf3f3c0fc0ff
noncomputable def c1184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1184trl c1184trr
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1184t⟩
theorem c1184tll_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tll.values = true := by
  decide +kernel
theorem c1184tlr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tlr.values = true := by
  decide +kernel
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1184tll c1184tlr (by decide +kernel) c1184tll_closed c1184tlr_closed
theorem c1184trl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184trl.values = true := by
  decide +kernel
theorem c1184trr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184trr.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1184trl c1184trr (by decide +kernel) c1184trl_closed c1184trr_closed
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 21626373207
noncomputable def c1185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f83c23f08f020cf4c023308cf100c43310f000000300cc03f00ff1
noncomputable def c1185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffccff3f3c0fc0ffcccfffec0cc3fe33fbcfe3ffb0f3
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1185t⟩
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tl.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tr.values = true := by
  decide +kernel
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 21626397207
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f83c23f08f020cf4c0233083f10cc4cf13f0000033003c000c4ff1
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff33fcfcf03f03fc0f3c0cf3333ff8cfef3f83fefffb0f3
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 25466245207
noncomputable def c1187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ffc0cc3fe3ff83f3f0f8c020f08cf100000310fc4cfe
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1187t⟩
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  decide +kernel
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 3709493207
noncomputable def c1188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc02f0fb03333c400d0000c0000c700d
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1188t⟩
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  decide +kernel
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 3709573207
noncomputable def c1189tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcf1e5400000022810001c788a059f6678fe50bdd99e3f943f76678fe50fb280000a04056678fe50bb280067903eca0019e40650a0067900000000010000019e3c4000028019e402b280067900b76678fe50
noncomputable def c1189tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2dd80cf3f459480000ccd01580cf3f46ecff1fcbb167efc7f2ec4acff1fcbb1fb3fc7f2ec6f7bf1fcbb1016fc7f2ec4b7bf1fcbb1000a0026ec6eca033c795fb280cf1e559428009b99000bc7f2ec7f7bf1fcbb1
noncomputable def c1189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741422122901) c1189tll c1189tlr
noncomputable def c1189trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfdef9e3d9c8b7be78f672bdef9e3d9c994580009e6016e000369a85b8000da6016f9e3d9c8002800060abb2800657c59428000302a16000033b7f76033cfd167d80cf3f440580000ced2b2800657c4002e78f60a
noncomputable def c1189trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19f60000a67000a006e17d942801b85fbdd80cf28fc056033ca3f2dd80cf28fff76033ca3fbb28004e0bc05600004832b28004e0bfecf80196722b3e00659caecf8019672a14c000120feca001382f
noncomputable def c1189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1785607026290) c1189trl c1189trr
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261494185937) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x67800673c78000), (unpackWindows 19 3 5 0x1f67eecf959f67effbdef7b96f7016ff652eca159467d9fbb2f7616ec0158ca140028000), c1189t⟩
theorem c1189tll_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tll.values = true := by
  decide +kernel
theorem c1189tlr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tlr.values = true := by
  decide +kernel
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741422122901) c1189tll c1189tlr (by decide +kernel) c1189tll_closed c1189tlr_closed
theorem c1189trl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189trl.values = true := by
  decide +kernel
theorem c1189trr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189trr.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1785607026290) c1189trl c1189trr (by decide +kernel) c1189trl_closed c1189trr_closed
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261494185937) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 4989493207
noncomputable def c1190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccfbf3e3c0b03ef0f8ff10f34031000030033c4c02
noncomputable def c1190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ccf3cfccff3c0cf333f3fb3fefffb0f3
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1190t⟩
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tl.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tr.values = true := by
  decide +kernel
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 4989573207
noncomputable def c1191tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd0cfc43ff100ff40f31000000fc0000c430f1
noncomputable def c1191tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fb00fe303f8c03e0cf083fc2c00f8f03e
noncomputable def c1191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c1191tll c1191tlr
noncomputable def c1191trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3300ccc0f30c3cccffe30ff8f3fec3ff8fffe
noncomputable def c1191trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c33cf33f3c30cf33fcc3ff33033cc3cf
noncomputable def c1191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1191trl c1191trr
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197630) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1191t⟩
theorem c1191tll_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tll.values = true := by
  decide +kernel
theorem c1191tlr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tlr.values = true := by
  decide +kernel
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c1191tll c1191tlr (by decide +kernel) c1191tll_closed c1191tlr_closed
theorem c1191trl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191trl.values = true := by
  decide +kernel
theorem c1191trr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191trr.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1191trl c1191trr (by decide +kernel) c1191trl_closed c1191trr_closed
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197630) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 8829445247
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e3cf8f023fc4c0230f80f133c430c000030000c43f1
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcfcfcc0cf333f033ccccffe33fbcfefffb0f3
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 8829445267
noncomputable def c1193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc3ec0cc00f33c4c02000030c00c40c2
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1193t⟩
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  decide +kernel
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 8829445287
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf8cfe3008f02f0f8cf10fc430c000030000c4ff1
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3f3cfccccfcccc0f33ffbffec0cf0f3
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 8829445327
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8c023c08cf1000030c00c4ff1
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3f3f3333f333f3fbffec0cf0f3
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 8829445347
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8c023c08cf1000030c00c4ff1
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3f3f3333f333f3fbffec0cf0f3
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 8829445367
noncomputable def c1197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e0008c023c080f133c430c000030000c4ff1
noncomputable def c1197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfc3cf3f3033f0330ccfffefcfbcfe00cf333
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1197t⟩
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  decide +kernel
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 8829445387
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8ff13008f0200c40f100003000c30cf1
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3f0f3cfcc0cf00cf033fcfbcfefffb333
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 8829445447
noncomputable def c1199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3ec0cccf1000033c00c4c02
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1199t⟩
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  decide +kernel
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 8829445547
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8ff13008f0200c40f100003000cf0cf1
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f3f3033cccfc0cf333fcfbcfefffb0f3
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 8829445567
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8f02030bc3e33c4ff1000033c00c4c02
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf003c30f333f0f3fffb033cccf3f3
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 8829445587
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3efcf8ff13008f0200c4cf100003000cf03f1
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3f0f3cfccccfc0cf333f3f8ffefff80f3
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 10109493207
noncomputable def c1203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8c023c08ff1000003133c430d
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3f3f3333f333f3fbffec0cf0f3
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1203t⟩
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tl.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 11389445207
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf8cfe3c0bc3e0cf8ff13008cf100000310fc4302
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3f3cfccccfcccc0f33ffbffec0cf0f3
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 12669445207
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcf8f0230fbc3e33c4ff1000003103c4c02
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3f3f30c3c0cf0ccf333fff8033c0cf0f3
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 15229445327
noncomputable def c1206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc02f0fb033f030031000000c3030cf1
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1206t⟩
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  decide +kernel
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 15229445367
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0803e3fc4cf10fc4c02f333f0c3333c0c0000c0c3c30031
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc0f3c3cccffc0cccfef3f8f3ef0f833efcfb333
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 15229445567
noncomputable def c1208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f333fcffe33f83fec0ccc0233c43f13ff0000f0f0cfc00c7c3e
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1208t⟩
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  decide +kernel
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 21629445227
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc02f0fb0330f30031000000c0330cf1
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 21629445327
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3fc4c023c0803100003000f30cf1
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fff3f333ff333f3fbffec0cf0f3
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 21629445487
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3ec0cccf100003fc00c4c02
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 22909493207
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0f34c023c08cf1000030000c4ff1
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fff3f333ff333f3fbffec0cf0f3
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 22909573207
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc23fc43fd300833100003c000c4cf1
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc3fccffcfff033f0fbcfefffb03f
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 24189445207
noncomputable def c1214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff03fccffc0cc3fe3ff83f3f0f8c020f08cf100000310fc4cfe
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1214t⟩
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  decide +kernel
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 25469445207
noncomputable def c1215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fc3ff3ffb0330fccc02f0f8cf100000310fc4cfe
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1215t⟩
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  decide +kernel
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 8832693207
noncomputable def c1216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccc2c0cc00d0000c0000c4c02
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1216t⟩
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  decide +kernel
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 8832709207
noncomputable def c1217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f3308033c0cc00230080310000c0000340c2
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1217t⟩
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  decide +kernel
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 8832717207
noncomputable def c1218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03ccc200cf0330034c020000c0000c40c2
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1218t⟩
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  decide +kernel
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 8851957207
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc200f4c023c08f000000c000c00031
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc3cf00fcc3f333033b03330ccf33
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 8861557207
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc20338f020308cc200c403d0000c003c00c02
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f00f0c3f30f3ccf0f330cc333cccc00f
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 8883957207
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc23f0803d3008f020f000310000c003c00331
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf3ccf0f3c0ccc33cccf3f3
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 8893557207
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f080fe3c08cc20f0803100f43000000c003c00c02
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33c3f3cfccf3330cf333c3cf00f
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 8832773207
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc02330b03300c43310000c00030003d
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 8861581207
noncomputable def c1224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03ccc2303b03303c403d0000c0000c4c02
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1224t⟩
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  decide +kernel
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 8893581207
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330803d3008f023c000310000c000c000f1
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc03f30f033f33330f8f3ec0cf0f3
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 8832789207
noncomputable def c1226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccc2c0cc00f00f4c020000c0000c40c2
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1226t⟩
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  decide +kernel
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 8832797207
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc200f4c023c08f000000c000c00031
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc03f30f033c0f33f0b033cccf0f3
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 12675845327
noncomputable def c1228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f033b03330ccc02000000c00c4cc2
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1228t⟩
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  decide +kernel
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 12675845527
noncomputable def c1229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33c03ccc2033b03300c433100000c000f0c02
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1229t⟩
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  decide +kernel
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 12679093207
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f033b03330ccc0200000310034cc2
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 12679173207
noncomputable def c1231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33c03ccc2033b0330cc403d00000c000c4c02
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  decide +kernel
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 12691845207
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f00fcc3cf3330cf333c3cc0ce3308fc230080000c000313c0b033
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 12695045207
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f033b03330ccc0200000310cc4cc2
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 12707845327
noncomputable def c1234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0fec0ccc3300c4c02000000c3030cc2
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1234t⟩
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  decide +kernel
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 12707845527
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc23f083313008f023cf00fc00003c030f0031
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf3ccf0f3c0ccc33cccf3f3
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part053
