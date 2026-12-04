import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c1093M : Machine 4 := unpackMachine4 707947477
noncomputable def c1093tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc33f33f0c0f0c3c03c30f000c303030c03f0
noncomputable def c1093tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73c13f07fc13307cc13ff00c1c3043c1
noncomputable def c1093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1093tll c1093tlr
noncomputable def c1093trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc38c0ef03830ecc08f02300bc020c0bf02
noncomputable def c1093trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f33f3bfcefc38ccef33b033
noncomputable def c1093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1093trl c1093trr
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1093t⟩
theorem c1093tll_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tll.values = true := by
  decide +kernel
theorem c1093tlr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tlr.values = true := by
  decide +kernel
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1093tll c1093tlr (by decide +kernel) c1093tll_closed c1093tlr_closed
theorem c1093trl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093trl.values = true := by
  decide +kernel
theorem c1093trr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093trr.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1093trl c1093trr (by decide +kernel) c1093trl_closed c1093trr_closed
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 711147477
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3040fdc3f700100c0c3030f00c1
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c08c0e
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 714347477
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203f70fdc0080c100c0c3030f30c1
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0ecc08f02fc08033
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 717547477
noncomputable def c1096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff02cc08f02303bc0203f70fd030403030c0c3cc304302
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1096t⟩
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  decide +kernel
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 723947477
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f703c00c0c3000f0c3c
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3303b03303ccf02f008302cc0bf02
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 727147477
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f40c100c0c3030f30c1
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3303b03303ccf02f008302cc0bf02
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 730347477
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00b0fd000b00203070c100c0c3030f00fd
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3003b00ecc08f02fc08c0e
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 739947477
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd30f00c100c0c30f0c30c1
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f0fb03303cff020c0b3023c08c3e
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 743147477
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3040fdc3f7c0100c0c3030f00c1
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc3ecc08f02fc0bc3e
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 746347477
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff02cc08f0230fbc0203f70fd030403030c0c3cc304302
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 749547477
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd30f00c100c0c30f0c30c1
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf033f0cc0f3fc08c3e0c0b3023c0bc3e
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 755947477
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f40fc00c0c3030f30fc
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c08c3e
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 759147477
noncomputable def c1105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff02cc08f0230fbc0203f70fd030403030c0c3cc304302
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1105t⟩
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  decide +kernel
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 3264755477
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3040fdc3f700100c0c3030f00c1
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f3c3cff020c0b3023c0b033
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 4544755477
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203f70fdc0080c100c0c3030f30c1
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f3c3cc033cc08f02fc0b033
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 5824755477
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0f3c3cff02cc08f02c0cfc0203f70fd030403030c0c3cc304302
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 8384755477
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f703c00c0c3000f0c3c
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc0cc0f3c3ccf02f008302cc0bf02
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 9664755477
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f7c3dc0f4c3d03f40c1c307c3000c0c3030f003d
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0cc0f3c3cff02c0cf302f0083023c08c33
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 12224755477
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf008302c3f4cfdf3f40c1c307c3000c0c3030f00fd
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0fc3cc00fc03cc33f0cc0333c0bf02c0cc0f3
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 14784755477
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd30f00c100c0c30f0c30c1
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03cf0f330fff020c0b3023c0b033
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 17344755477
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0f3c3cff02cc08f02c0cfc0203f70fd030403030c0c3cc304302
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 18624755477
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd30f00c100c0c30f0c30c1
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0f3c3ccc3ffc0b0330c0b3023c0bc33
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 22464755477
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0f3c3cff02cc08f02c0cfc0203f70fd030403030c0c3cc304302
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 707971477
noncomputable def c1116tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fc33f303c3fc3ff030f30f00fc0c3000c303003c33f0
noncomputable def c1116tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff040fd0f073c13f070c13307ffccff0ffc0307cc1
noncomputable def c1116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1116tll c1116tlr
noncomputable def c1116trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0ecc08f02fc08c02f008ffd0ff73fdfff4302
noncomputable def c1116trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f3c0cc0f3c3cfcce3f3bf0ecc38f0e333bfce
noncomputable def c1116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1116trl c1116trr
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1116t⟩
theorem c1116tll_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tll.values = true := by
  decide +kernel
theorem c1116tlr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tlr.values = true := by
  decide +kernel
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1116tll c1116tlr (by decide +kernel) c1116tll_closed c1116tlr_closed
theorem c1116trl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116trl.values = true := by
  decide +kernel
theorem c1116trr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116trr.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1116trl c1116trr (by decide +kernel) c1116trl_closed c1116trr_closed
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 711171477
noncomputable def c1117tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff33fcffc0c3c33f03f0cfc0cf000c0c30f3c0ff0
noncomputable def c1117tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4fc1ff0703dc3043c1fff300103073c1
noncomputable def c1117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1117tll c1117tlr
noncomputable def c1117trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0c3b3023c0bf02300bc02cff4ffdfff4302
noncomputable def c1117trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf03303cf0f3f338fce3c3bf0e333bfce
noncomputable def c1117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1117trl c1117trr
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1117t⟩
theorem c1117tll_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tll.values = true := by
  decide +kernel
theorem c1117tlr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tlr.values = true := by
  decide +kernel
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1117tll c1117tlr (by decide +kernel) c1117tll_closed c1117tlr_closed
theorem c1117trl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117trl.values = true := by
  decide +kernel
theorem c1117trr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117trr.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1117trl c1117trr (by decide +kernel) c1117trl_closed c1117trr_closed
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 714371477
noncomputable def c1118tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x36f1dabf7131bc76afdc48af1dabf713726007da98000ddabf7124cc76afdc45c9801f6a60d15807da98c45601f6a61864800018000000000601664800018001a20001631926007da98
noncomputable def c1118tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc6e43ed6cc4d15800030293243ed6cc77888fb57ad8ae43ed6cc4db90fb5b315e223ed5eb64c30003ea501a23ed5eb40000003201662201f5753788807d5d48acc000fa959888fb57ad
noncomputable def c1118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1617189918164) c1118tll c1118tlr
noncomputable def c1118trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdc99dadb12806df6b6c4a5c99dadb128d15f6b6c4ac457dadb12992676b6c4a66363ed64f806d8fb593e5e363ed64fa2b9000060e64980000c0800000643029324000183b78d8fb593e
noncomputable def c1118trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xdbc0fb58dbc6f03ed636e2bc0fb58db930c000120c003000389393303ed636f1158003976dc98000e5d8db9007d6566637dadb12b78df6b6c4ac6e401f595a2b30000483
noncomputable def c1118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1618656062538) c1118trl c1118trr
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590748513026) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xfa3ed40018000), (unpackWindows 25 3 5 0x6f1b6636bc6c06de37836f126622bc637236e5264a2b96f116622bc44068ee4c6498b9331159a2b930d15980030000), c1118t⟩
theorem c1118tll_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tll.values = true := by
  decide +kernel
theorem c1118tlr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tlr.values = true := by
  decide +kernel
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1617189918164) c1118tll c1118tlr (by decide +kernel) c1118tll_closed c1118tlr_closed
theorem c1118trl_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118trl.values = true := by
  decide +kernel
theorem c1118trr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118trr.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1618656062538) c1118trl c1118trr (by decide +kernel) c1118trl_closed c1118trr_closed
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590748513026) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 727171477
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x67ce106ad7acc000ee94067c2106ad0000000c804067c20d5cc019f383573000041b3201000d0836af00004e0d99833d601de660067800058c000000006016648000180000108366600035e6dabc
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc000de4c00341b379301aa3bce0d806ace1083633d779c20d9eb3000048301ab08420d8000366430233d708420d8cf58000302000d0841b540035e706d500000190c08cf5ce10836
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27798746797) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3b8ef3836779c270842109c1b08340018000), (unpackWindows 5 3 5 0xcf33d6f5980030000), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27798746797) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 730371477
noncomputable def c1120tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x59b65f559480064400df2d50059b5594993800019f54d7510059b0df559481912c00df5460059b003499380000000000c00b189000003000064400002c30059b49949938
noncomputable def c1120tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x167d565f6d1912c0000180801910df54d2d0005834997db4001665265f6d0000000031004000065f5440100645565f2d5000004997d55800001565f556112c60000df25
noncomputable def c1120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1723516570452) c1120tll c1120tlr
noncomputable def c1120trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x66523a04600019f55239d8019d0df552360067597d548d800060d23a0460064400d238b8019149948e2e00001f544180800005523961a0000123a05868019155948e2e
noncomputable def c1120trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x59948e6e0c000665f5511300059f5526cec00160d239b8344b180000240c00060000d1131912c349949f8644b6526527e1912df55949f800060df55113
noncomputable def c1120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110273285378686) c1120trl c1120trr
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3212802) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 6 0x5597d265f0037df55965264349965f5437d55594926527d54800d265238348e0000c0000), (unpackWindows 6 3 6 0x5801911912d12c6000180000), c1120t⟩
theorem c1120tll_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tll.values = true := by
  decide +kernel
theorem c1120tlr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlr.values = true := by
  decide +kernel
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1723516570452) c1120tll c1120tlr (by decide +kernel) c1120tll_closed c1120tlr_closed
theorem c1120trl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trl.values = true := by
  decide +kernel
theorem c1120trr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trr.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110273285378686) c1120trl c1120trr (by decide +kernel) c1120trl_closed c1120trr_closed
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3212802) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 739971477
noncomputable def c1121tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f0cfc3fc3ff030f3cf00fc3c3000c0c3033c33f0
noncomputable def c1121tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdcf04fc1ff040c1c304ffc0ff33fcfff03c1
noncomputable def c1121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1121tll c1121tlr
noncomputable def c1121trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f833ecc08f02fc0bffdf00b3fdf3f43fd3ff4302
noncomputable def c1121trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf03303cf0f3f3f8ffe3cfbf3e33fbffe
noncomputable def c1121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1121trl c1121trr
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1121t⟩
theorem c1121tll_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tll.values = true := by
  decide +kernel
theorem c1121tlr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tlr.values = true := by
  decide +kernel
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1121tll c1121tlr (by decide +kernel) c1121tll_closed c1121tlr_closed
theorem c1121trl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121trl.values = true := by
  decide +kernel
theorem c1121trr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121trr.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1121trl c1121trr (by decide +kernel) c1121trl_closed c1121trr_closed
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 743171477
noncomputable def c1122tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff0ffc33f3cfc0ff0ff0ffc03f000c0c30cfc0c3c
noncomputable def c1122tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd3f07fc1f0f7cc10f070c1f0040c133073c1
noncomputable def c1122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1122tll c1122tlr
noncomputable def c1122trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f833e3c0bf0230fbc020c08ffd0ff73fdfff7302
noncomputable def c1122trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf03303cf0f3f3f8ffe3cfbf3e33fbffe
noncomputable def c1122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1122trl c1122trr
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1122t⟩
theorem c1122tll_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tll.values = true := by
  decide +kernel
theorem c1122tlr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tlr.values = true := by
  decide +kernel
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1122tll c1122tlr (by decide +kernel) c1122tll_closed c1122tlr_closed
theorem c1122trl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122trl.values = true := by
  decide +kernel
theorem c1122trr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122trr.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1122trl c1122trr (by decide +kernel) c1122trl_closed c1122trr_closed
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 746371477
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fff7fffdf03f7fffc003043ffd0fff0303c03ff0f3f0000c33030fcfc0fffc
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c033003ccfffefcff83ffeffffbf0fe0cffbf03efc00803023c3f8f3fe
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 755971477
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00cc00f30cff8f00200c083ffef03f40ffc00304f3f0000c330300c0f03ffd
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 759171477
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff430fd00ff40fc10fff000c1f03f433fc0c3f003fc03fc00030cc0c0f3f00c0f00ffc
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3003cc03f33fff8f3fe0fffbc0333c3f8f03e0c3f803020fff4f00203c0833fe
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 707979477
noncomputable def c1126tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc33f33f0c0f0c3c03c30f000c303030c03f0
noncomputable def c1126tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73c13f07fc13307cc13ff00c1c3043c1
noncomputable def c1126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1126tll c1126tlr
noncomputable def c1126trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc38c0ef03830ecc08f02300bc020c0bf02
noncomputable def c1126trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f33f3bfcefc38ccef33b033
noncomputable def c1126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1126trl c1126trr
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1126t⟩
theorem c1126tll_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tll.values = true := by
  decide +kernel
theorem c1126tlr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tlr.values = true := by
  decide +kernel
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1126tll c1126tlr (by decide +kernel) c1126tll_closed c1126tlr_closed
theorem c1126trl_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126trl.values = true := by
  decide +kernel
theorem c1126trr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126trr.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1126trl c1126trr (by decide +kernel) c1126trl_closed c1126trr_closed
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 711179477
noncomputable def c1127tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1c0040c1c304cfc00c0c3030f0ffc
noncomputable def c1127tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff40fdc3f7fc10f073c13f0703d
noncomputable def c1127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1127tll c1127tlr
noncomputable def c1127trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3bc0e0c38f02f008302cc0bf02
noncomputable def c1127trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf033fc3bcceff380f3
noncomputable def c1127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1127trl c1127trr
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1127t⟩
theorem c1127tll_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tll.values = true := by
  decide +kernel
theorem c1127tlr_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tlr.values = true := by
  decide +kernel
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1127tll c1127tlr (by decide +kernel) c1127tll_closed c1127tlr_closed
theorem c1127trl_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127trl.values = true := by
  decide +kernel
theorem c1127trr_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127trr.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1127trl c1127trr (by decide +kernel) c1127trl_closed c1127trr_closed
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 717579477
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303023c0080302303f733c13cf07c0fdc030730fc00304303c000c330300c3f033c1
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fccc3f3c03cfc033003cc03f30fc38cf0ef3c380f0ef0c08f00ec3c3b3f0e
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 723979477
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26b30003ea59bf0000fa940000003201de260031f537898003af434d601f6c6400376d0dcc36f1db43731f84800018000000000601664800018001a600016331bc76d0dcc
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xdbc007d9dbc6f001f676e6fc0000483de363edb10a6b30000483000c000e64f1378000c32de263eda0fb13a800060e34d60000c08000006430201a63eda0b806d8fb6c42
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3382153042785) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xfa3ed80018000), (unpackWindows 12 3 5 0xde36036f1bc1b789bf1bc4c069e26f34d735980030000), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3382153042785) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 727179477
noncomputable def c1130tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x34d601f7066ba9dacfaf401a7dc42bd00000003201aea6000ebd2ba9818faf400000000601664800018001a60001632ba9b2cfaf4
noncomputable def c1130tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ba9dad67d5aea60031f56ba981967d5aea6cb59f5675d5acfecd9acc000fa9675d018fecd9d74cb3fb340037710ecd
noncomputable def c1130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102882329) c1130tll c1130tlr
noncomputable def c1130trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x353ab2d6b3e01a63ee20bb53a800cb3ed4ea065acf800043b830234eb67f71a4d35800030200000190c0b53a800060e
noncomputable def c1130trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3621d9e39d7401f678e75d31fd9e39d7567f678e6b3000048334ea3ee3508d3abfb8d4201a6fee21580030003993
noncomputable def c1130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3657930992446) c1130trl c1130trr
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 909109091433) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xc43b67f58fe807d7f703ee2d6b32d6032ddc42d67b2cf031e00300018000), (unpackWindows 8 3 5 0x9d7469d6ba980d334d735980030000), c1130t⟩
theorem c1130tll_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130tll.values = true := by
  decide +kernel
theorem c1130tlr_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130tlr.values = true := by
  decide +kernel
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102882329) c1130tll c1130tlr (by decide +kernel) c1130tll_closed c1130tlr_closed
theorem c1130trl_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130trl.values = true := by
  decide +kernel
theorem c1130trr_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130trr.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3657930992446) c1130trl c1130trr (by decide +kernel) c1130trl_closed c1130trr_closed
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 909109091433) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 730379477
noncomputable def c1131tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1a3da667d016d8fb4cb801a2c6667d0068d1999f405b6c6332e016dd18ccb800000000601664800018001a2000163016df68ccb8
noncomputable def c1131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x64302002d4667bb400b7699eed34560000c08000533da59345601f68662b30003ea50000ccf696400b3199eed
noncomputable def c1131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1131tll c1131tlr
noncomputable def c1131trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3466c631998068b18c74e01a34631d38068f68c74e000cc63bd18003518ef460000c77ac6800051deb1a01a23ed1cb8003768ef46
noncomputable def c1131trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb768edfb000d4cf634c00b318edfb002d463b7ec00300038933467da31998d198fb46668acc000120c003333d8d3
noncomputable def c1131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 900283811430) c1131trl c1131trr
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108741378) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x14cf599e807ded3346658cc8fb4ed1d46398c7768ca318c6300018000), (unpackWindows 6 3 5 0xb00d1345715980030000), c1131t⟩
theorem c1131tll_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tll.values = true := by
  decide +kernel
theorem c1131tlr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tlr.values = true := by
  decide +kernel
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1131tll c1131tlr (by decide +kernel) c1131tll_closed c1131tlr_closed
theorem c1131trl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131trl.values = true := by
  decide +kernel
theorem c1131trr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131trr.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 900283811430) c1131trl c1131trr (by decide +kernel) c1131trl_closed c1131trr_closed
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108741378) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 739979477
noncomputable def c1132tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3ff030f3c3c33c3cf000c0c30f0c0ff0
noncomputable def c1132tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7fc103f70fd0f073c1fff00c1c304fc1
noncomputable def c1132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1132tll c1132tlr
noncomputable def c1132trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fb3023c0bf02fff7c020ff73fd3ff4302
noncomputable def c1132trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3f3fbffeccf8f3efcfb033
noncomputable def c1132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1132trl c1132trr
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1132t⟩
theorem c1132tll_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tll.values = true := by
  decide +kernel
theorem c1132tlr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tlr.values = true := by
  decide +kernel
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1132tll c1132tlr (by decide +kernel) c1132tll_closed c1132tlr_closed
theorem c1132trl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132trl.values = true := by
  decide +kernel
theorem c1132trr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132trr.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1132trl c1132trr (by decide +kernel) c1132trl_closed c1132trr_closed
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 743179477
noncomputable def c1133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc133f0ffc00c0c3030f3c01
noncomputable def c1133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f7c3dcf04fc1ff040fd
noncomputable def c1133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1133tll c1133tlr
noncomputable def c1133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbf0230fbc3e0c0b3023ff7ffdf008f02
noncomputable def c1133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcfffe3cfbf3ef3fb033
noncomputable def c1133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1133trl c1133trr
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1133t⟩
theorem c1133tll_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tll.values = true := by
  decide +kernel
theorem c1133tlr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tlr.values = true := by
  decide +kernel
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1133tll c1133tlr (by decide +kernel) c1133tll_closed c1133tlr_closed
theorem c1133trl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trl.values = true := by
  decide +kernel
theorem c1133trr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trr.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1133trl c1133trr (by decide +kernel) c1133trl_closed c1133trr_closed
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 755979477
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00cc00f33c00803020fcf800c13cf04303c000c33030033f3c0fd
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0x3c3f00), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 759179477
noncomputable def c1135tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd15807bb1901a36cb67b0068eecf9ec0000000c804068d6ad9ec00000000601664800018001a20001630068e6ad9ec
noncomputable def c1135tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a35ad5b340035b2ddc5000dbb3f71400356addc5000196eec6400059fbb198acc000f69400366addc5
noncomputable def c1135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89897753) c1135tll c1135tlr
noncomputable def c1135trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x34675ad6ad80003f7630201a23dd9eb8000006430201a36cd5b34068eed96cd34560000c080003776302
noncomputable def c1135trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd67ee36c00355bb8db000d96ee36e2b3000048334676cd6ad8d19eed9ab634663ddb2f80030003893
noncomputable def c1135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 900306000566) c1135trl c1135trr
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28159203021) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x167ef2ddd5bb00f7bb647bb5b35cd6b5ad7767db2dcd5b5ab40018000), (unpackWindows 5 3 5 0xd1345715980030000), c1135t⟩
theorem c1135tll_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tll.values = true := by
  decide +kernel
theorem c1135tlr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tlr.values = true := by
  decide +kernel
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89897753) c1135tll c1135tlr (by decide +kernel) c1135tll_closed c1135tlr_closed
theorem c1135trl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trl.values = true := by
  decide +kernel
theorem c1135trr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trr.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 900306000566) c1135trl c1135trr (by decide +kernel) c1135trl_closed c1135trr_closed
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28159203021) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 1984787477
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c080fdc3f4c0230f00c100c0c3000f30c1
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f03303cf0f3cf08fc23c0bf020f0bfc2
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 3264787477
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0b302c00b0fd000bc0200f40c1c304c3c00c0c3000040fd
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc3cf03303cc00fff0b3c23f0b0c2fc080c20f08033
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 5824787477
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c0b0fdf00830203070c100c0c3030f00fd
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c0f3c3cc00fff080330f0b3c23f0b033
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 10944787477
noncomputable def c1139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b0fdf00830203070c100c0c3030f00fd
noncomputable def c1139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c0f3c3cc0cf3f0bfc2fc083c2cf0b033
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1139t⟩
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tl.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tr.values = true := by
  decide +kernel
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 14784787477
noncomputable def c1140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b0fdf00830203070c100c0c3030f00fd
noncomputable def c1140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc0f3c3cc0ff3f0bfc2fc083c2cf0b033
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1140t⟩
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  decide +kernel
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 23744787477
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b0fdf00830203070c100c0c3030f00fd
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc0f3c3cc0ff3f0bfc2fc083c2cf0b033
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 707995477
noncomputable def c1142tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfcc0f0c3cc3f30f00fc0c3000c303003c33f0
noncomputable def c1142tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc103f43c1cf04fc1c304cc13ff3ffc0307cc1
noncomputable def c1142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1142tll c1142tlr
noncomputable def c1142trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e3c38c0ef03830ecc08f02300bc020c0bf02
noncomputable def c1142trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0f30fcf3f3ff3b033333bcce3f380f3
noncomputable def c1142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1142trl c1142trr
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1142t⟩
theorem c1142tll_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tll.values = true := by
  decide +kernel
theorem c1142tlr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tlr.values = true := by
  decide +kernel
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1142tll c1142tlr (by decide +kernel) c1142tll_closed c1142tlr_closed
theorem c1142trl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142trl.values = true := by
  decide +kernel
theorem c1142trr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142trr.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1142trl c1142trr (by decide +kernel) c1142trl_closed c1142trr_closed
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 711195477
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c3040fdc3f7cfcc004c3c00c0c3033f00c1
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0f30fcf3f3f03b033cc08f02fc080f3
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 714395477
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00830203f70fdc00bcfc0304c3c00c0c3033f30c1
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0f30fcf3f300cf0333c0bf02f0380f3
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 717595477
noncomputable def c1145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c0b0c103f70fd33f3cfc00c0c3030f00c1
noncomputable def c1145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cc0f33c0bf02f03b0f3
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1145t⟩
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tl.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tr.values = true := by
  decide +kernel
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 723995477
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdf0080c1c3040fdf0f0cfc00c0c3030f3cfc
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0f30fcf3f3f03b033cc08f02fc080f3
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 730395477
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf008302c00b0fd0008c02c307cfc0304c3c00c0c3033f00fd
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcc0f3c3cf3f300ccc0ef03800e3c0bf02c03b033
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 743195477
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf008302c3040fdc3f7cfcf004c3c00c0c3033f00c1
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0f30fcf3f3f0fb0333c0bf0230f80f3
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 746395477
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c0b0c103f70fd33f3cfc00c0c3030f00c1
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cc0f33c0bf02f0fb0f3
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 755995477
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c0b0c103f70fd33f3cfc00c0c3030f00c1
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cc0f33c0bf02f0fb0f3
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 704651497
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cfc3303cff02cc08f0230cfccdc304ccd30f0030f0c303c0304302
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 704659497
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370c1003700d30f000100c0c30f0c00c1
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cff0200cfc330c0b302f334002c008f02
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 707867497
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3f0cc0f3fc0b3023c0b00ef3370c13334c3c00c3c300304302
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 711067497
noncomputable def c1154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370c103370cd30f000100c0c30f0c00c1
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf00e00cfc333c0bf02c008302cc0800e
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1154t⟩
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 714267497
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd30f00c100c0c30f0c30c1
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033f0cc0f3fc0800e0c0b3023c0b00e
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 717467497
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd30f00c100c0c30f0c30c1
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cfc3303cc00ecc08f02fc0b00e
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 723867497
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303cc00ef334302c0380c10337c3000c0c3030f0ccd
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 727067497
noncomputable def c1158tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0070013004c3c00c0c30f0c0001
noncomputable def c1158tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc334c0dc30400dc037c0d
noncomputable def c1158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1158tll c1158tlr
noncomputable def c1158trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0b3023c0bc02000b0023008302
noncomputable def c1158trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303cc033c038c0ef03b033
noncomputable def c1158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1158trl c1158trr
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1158t⟩
theorem c1158tll_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tll.values = true := by
  decide +kernel
theorem c1158tlr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tlr.values = true := by
  decide +kernel
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1158tll c1158tlr (by decide +kernel) c1158tll_closed c1158tlr_closed
theorem c1158trl_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158trl.values = true := by
  decide +kernel
theorem c1158trr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158trr.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1158trl c1158trr (by decide +kernel) c1158trl_closed c1158trr_closed
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 730267497
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xb002c334ccdf3340c1c307c3000c0c3030f00cd
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f300cf033f0cff02003b302f0083023c0b00e
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 733467497
noncomputable def c1160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3303cc302c038c330304ccd00c3c3030f3ccd
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1160t⟩
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  decide +kernel
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 739867497
noncomputable def c1161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3040cdc334c3c00c0c30f0c00c1
noncomputable def c1161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0fbc3303cff020c0b3023c0803e
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1161t⟩
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tl.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tr.values = true := by
  decide +kernel
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 743067497
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370c13334c0100c3c3030f00c1
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303cc03ecc08f02fc0b03e
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 746267497
noncomputable def c1163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd30f00c100c0c30f0c30c1
noncomputable def c1163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf033f0cc0f3fc0803e0c0b3023c0b03e
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1163t⟩
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  decide +kernel
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 749467497
noncomputable def c1164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cfc3303cf03e3c0bf0230cc3023337ccd0304030f0c0c3cc307302
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1164t⟩
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  decide +kernel
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 759067497
noncomputable def c1165tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c307f33c00307f03c000c3f0300c0f0333c
noncomputable def c1165tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf337f0cd03337fcc1033043cc13f304f0cd
noncomputable def c1165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258241) c1165tll c1165tlr
noncomputable def c1165trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccfbc33e0ccf8033eff3340302f00f8c33e
noncomputable def c1165trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cc0cf33f3ccf0f33c0cff033003cff0f3
noncomputable def c1165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c1165trl c1165trr
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1165t⟩
theorem c1165tll_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tll.values = true := by
  decide +kernel
theorem c1165tlr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tlr.values = true := by
  decide +kernel
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258241) c1165tll c1165tlr (by decide +kernel) c1165tll_closed c1165tlr_closed
theorem c1165trl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165trl.values = true := by
  decide +kernel
theorem c1165trr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165trr.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c1165trl c1165trr (by decide +kernel) c1165trl_closed c1165trr_closed
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 765467497
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfc330c0b03e03cc0c13334c3c00c3c30f0f3ccd
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 1984675497
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f03cf0f3fc0b3023c0bc33f3370c13334c3c00c3c300304302
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 4544675497
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd30f00c100c0c30f0c30c1
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0f3c3cc00ffc080330c0b3023c0bc33
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 8384675497
noncomputable def c1169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03fc33f33430203cc0c10337c3000c0c3030f0ccd
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1169t⟩
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  decide +kernel
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 10944675497
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xb002c334ccdf3340c1c307c3000c0c3030f00cd
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00ff0cc0f3c3cff0200cf302f0083023c0b033
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 17344675497
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd30f00c100c0c30f0c30c1
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0f3c3cc03ffc0b0330c0b3023c0bc33
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 21184675497
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03043c13ff0cfcf3f3ffcffc03f03fc0cf000c3c30f3c0c3c
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0fff3ffc3ffc3f03ffcff0fcfc3303cffcd0f34fcd0c0b03f
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 23744675497
noncomputable def c1173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf03f330bcc2f0ccccdf334c3c00c3c300304302
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1173t⟩
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  decide +kernel
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 704691497
noncomputable def c1174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf303cccf30c08ccdf337c33fcf033c3cf0c3c00c3c30f0f00c1
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1174t⟩
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  decide +kernel
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 704699497
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x118d2464cf58003a250000000c80400051949190000c8d2464067d1918d0019ec8c6340067800058c00000000601eb48000180019e3a32340067c6318d0
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcc8d1f2c00346347cb33d6000120c0030003793000d4651f2c00000643020000ca48c080033231a3d000c3a328f40035191a3d000d18c68f40004692302
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783546413) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x231a3234a32801d2318b231a3223a300018000), (unpackWindows 4 3 5 0x19e67ac0030000), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783546413) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 711107497
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33023337ccd0c080c100c3c3030f30c1
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303ccf0efc0830ecc3bf0e
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 717507497
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33023337ccd0c080c100c3c3030f30c1
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303ccf0efc0830ecc3bf0e
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 723907497
noncomputable def c1178tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1eba80718e0000d1c32ef0067c70c5cc35ea000e380000470c99800000000601eb48000180019e00016300030f0cbbc
noncomputable def c1178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ae01c7154000619320133d6000f094d7ac6318e07aea38c6380d7a8e318e07aeb18c63800000003201
noncomputable def c1178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 926237006048) c1178tll c1178tlr
noncomputable def c1178trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc38e1978067807862e019f18e18b8000006430201ae38c7154cf5c631c5501af18c71540003264302
noncomputable def c1178trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1af18e2acc06b8e38ab333d718e2acc06b8078ab333d6000120c0030003793000d864de4ccf58e38ab3
noncomputable def c1178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 878937694) c1178trl c1178trr
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890549509205) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x231c0e3800f1864e3188e3100e31c300018000), (unpackWindows 5 3 5 0xd7019e67ac0030000), c1178t⟩
theorem c1178tll_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tll.values = true := by
  decide +kernel
theorem c1178tlr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tlr.values = true := by
  decide +kernel
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 926237006048) c1178tll c1178tlr (by decide +kernel) c1178tll_closed c1178tlr_closed
theorem c1178trl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trl.values = true := by
  decide +kernel
theorem c1178trr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trr.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 878937694) c1178trl c1178trr (by decide +kernel) c1178trl_closed c1178trr_closed
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890549509205) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
