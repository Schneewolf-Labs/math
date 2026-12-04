import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c4809M : Machine 4 := unpackMachine4 16696775257
noncomputable def c4809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cfff0f8ffd0fcbcfe33f43f103f43cc00c03f003c43fd
noncomputable def c4809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4809t⟩
theorem c4809t_closed : every (GhostNGram.checkLocal c4809M c4809S 1) c4809t.values = true := by
  decide +kernel
noncomputable def c4809 : VerifiedNonhalting4 := ⟨c4809M,
  GhostNGram.check_neverHalts c4809M c4809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4809t_closed)⟩
noncomputable def c4810M : Machine 4 := unpackMachine4 16696775277
noncomputable def c4810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0ff80fef3fbffe0fc8cfd3ff40f100c03cc0fc7c3e
noncomputable def c4810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4810t⟩
theorem c4810t_closed : every (GhostNGram.checkLocal c4810M c4810S 1) c4810t.values = true := by
  decide +kernel
noncomputable def c4810 : VerifiedNonhalting4 := ⟨c4810M,
  GhostNGram.check_neverHalts c4810M c4810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4810t_closed)⟩
noncomputable def c4811M : Machine 4 := unpackMachine4 16696775297
noncomputable def c4811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfd0ff4ffd03c43f100c03f00f300fd
noncomputable def c4811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcffef0f8cfef3fbffe
noncomputable def c4811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4811tl c4811tr
noncomputable def c4811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4811t⟩
theorem c4811tl_closed : every (GhostNGram.checkLocal c4811M c4811S 1) c4811tl.values = true := by
  decide +kernel
theorem c4811tr_closed : every (GhostNGram.checkLocal c4811M c4811S 1) c4811tr.values = true := by
  decide +kernel
theorem c4811t_closed : every (GhostNGram.checkLocal c4811M c4811S 1) c4811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4811tl c4811tr (by decide +kernel) c4811tl_closed c4811tr_closed
noncomputable def c4811 : VerifiedNonhalting4 := ⟨c4811M,
  GhostNGram.check_neverHalts c4811M c4811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4811t_closed)⟩
noncomputable def c4812M : Machine 4 := unpackMachine4 16696775337
noncomputable def c4812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfef0fbf3efff8cfd3ff43cc00c033003c43f2
noncomputable def c4812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4812t⟩
theorem c4812t_closed : every (GhostNGram.checkLocal c4812M c4812S 1) c4812t.values = true := by
  decide +kernel
noncomputable def c4812 : VerifiedNonhalting4 := ⟨c4812M,
  GhostNGram.check_neverHalts c4812M c4812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4812t_closed)⟩
noncomputable def c4813M : Machine 4 := unpackMachine4 16696775357
noncomputable def c4813tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9ac0a0400042b02816ade09d60b1eb7827582c0000000ca05ab7d61582c7adf58560b0000561581c00000000600000013581c01db58560b0076827582c
noncomputable def c4813tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1da0001239ab780009a65bd6004eaf4000006538200015814e08ed5ceb0abd5bd73ac2af4ed5c2b0abd000f0ac2ad4003ceb0ab55bd70ac2af4ed58013abd
noncomputable def c4813tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939563701) c4813tll c4813tlr
noncomputable def c4813trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7ade000273800380036976ade09d5709eb782755c26ade0002739ab7d6155c27adf5855709eb781355c201da04d5709ab781355c201db585570807682755c2
noncomputable def c4813trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b56004df5d6f580137d75bd70ac1f5ced5ceb07d75bd73ac1f5ced5a6b07d75bd69ac1f5ced580097d7000f0ac1a5c003ceb06975bd60025f5ced5c2b07d7
noncomputable def c4813tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 980092567) c4813trl c4813trr
noncomputable def c4813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110842210726) c4813tl c4813tr
noncomputable def c4813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x13ad615026a004e75842b04d6000240018000), (unpackWindows 7 3 5 0xf5bdab780ed5bd676ac0038000), c4813t⟩
theorem c4813tll_closed : every (GhostNGram.checkLocal c4813M c4813S 2) c4813tll.values = true := by
  decide +kernel
theorem c4813tlr_closed : every (GhostNGram.checkLocal c4813M c4813S 2) c4813tlr.values = true := by
  decide +kernel
theorem c4813tl_closed : every (GhostNGram.checkLocal c4813M c4813S 2) c4813tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939563701) c4813tll c4813tlr (by decide +kernel) c4813tll_closed c4813tlr_closed
theorem c4813trl_closed : every (GhostNGram.checkLocal c4813M c4813S 2) c4813trl.values = true := by
  decide +kernel
theorem c4813trr_closed : every (GhostNGram.checkLocal c4813M c4813S 2) c4813trr.values = true := by
  decide +kernel
theorem c4813tr_closed : every (GhostNGram.checkLocal c4813M c4813S 2) c4813tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 980092567) c4813trl c4813trr (by decide +kernel) c4813trl_closed c4813trr_closed
theorem c4813t_closed : every (GhostNGram.checkLocal c4813M c4813S 2) c4813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110842210726) c4813tl c4813tr (by decide +kernel) c4813tl_closed c4813tr_closed
noncomputable def c4813 : VerifiedNonhalting4 := ⟨c4813M,
  GhostNGram.check_neverHalts c4813M c4813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4813t_closed)⟩
noncomputable def c4814M : Machine 4 := unpackMachine4 16696775437
noncomputable def c4814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f8cfff3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c4814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4814t⟩
theorem c4814t_closed : every (GhostNGram.checkLocal c4814M c4814S 1) c4814t.values = true := by
  decide +kernel
noncomputable def c4814 : VerifiedNonhalting4 := ⟨c4814M,
  GhostNGram.check_neverHalts c4814M c4814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4814t_closed)⟩
noncomputable def c4815M : Machine 4 := unpackMachine4 16696775457
noncomputable def c4815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c40300ff0cfd
noncomputable def c4815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4815t⟩
theorem c4815t_closed : every (GhostNGram.checkLocal c4815M c4815S 1) c4815t.values = true := by
  decide +kernel
noncomputable def c4815 : VerifiedNonhalting4 := ⟨c4815M,
  GhostNGram.check_neverHalts c4815M c4815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4815t_closed)⟩
noncomputable def c4816M : Machine 4 := unpackMachine4 16696775477
noncomputable def c4816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffffe33ffcfef0f8cfe3ff8ffd33f43fd03c40300fc03fc0fc43f2
noncomputable def c4816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4816t⟩
theorem c4816t_closed : every (GhostNGram.checkLocal c4816M c4816S 1) c4816t.values = true := by
  decide +kernel
noncomputable def c4816 : VerifiedNonhalting4 := ⟨c4816M,
  GhostNGram.check_neverHalts c4816M c4816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4816t_closed)⟩
noncomputable def c4817M : Machine 4 := unpackMachine4 16696775497
noncomputable def c4817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c40300ff0cfd
noncomputable def c4817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4817t⟩
theorem c4817t_closed : every (GhostNGram.checkLocal c4817M c4817S 1) c4817t.values = true := by
  decide +kernel
noncomputable def c4817 : VerifiedNonhalting4 := ⟨c4817M,
  GhostNGram.check_neverHalts c4817M c4817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4817t_closed)⟩
noncomputable def c4818M : Machine 4 := unpackMachine4 16696775537
noncomputable def c4818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfe0fcbc3efff83f133f43fc00c03f003c4ffd
noncomputable def c4818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4818t⟩
theorem c4818t_closed : every (GhostNGram.checkLocal c4818M c4818S 1) c4818t.values = true := by
  decide +kernel
noncomputable def c4818 : VerifiedNonhalting4 := ⟨c4818M,
  GhostNGram.check_neverHalts c4818M c4818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4818t_closed)⟩
noncomputable def c4819M : Machine 4 := unpackMachine4 16696775557
noncomputable def c4819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff0fbcfefff8cfd3ff40f100c03fc0fc43f2
noncomputable def c4819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4819t⟩
theorem c4819t_closed : every (GhostNGram.checkLocal c4819M c4819S 1) c4819t.values = true := by
  decide +kernel
noncomputable def c4819 : VerifiedNonhalting4 := ⟨c4819M,
  GhostNGram.check_neverHalts c4819M c4819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4819t_closed)⟩
noncomputable def c4820M : Machine 4 := unpackMachine4 16696775577
noncomputable def c4820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffc3ef3fbffe33f4ffd00c03fc03c43f2
noncomputable def c4820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4820t⟩
theorem c4820t_closed : every (GhostNGram.checkLocal c4820M c4820S 1) c4820t.values = true := by
  decide +kernel
noncomputable def c4820 : VerifiedNonhalting4 := ⟨c4820M,
  GhostNGram.check_neverHalts c4820M c4820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4820t_closed)⟩
noncomputable def c4821M : Machine 4 := unpackMachine4 16696783217
noncomputable def c4821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff0fbcfefff83fd3ff43f100c00f133f43f2
noncomputable def c4821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4821t⟩
theorem c4821t_closed : every (GhostNGram.checkLocal c4821M c4821S 1) c4821t.values = true := by
  decide +kernel
noncomputable def c4821 : VerifiedNonhalting4 := ⟨c4821M,
  GhostNGram.check_neverHalts c4821M c4821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4821t_closed)⟩
noncomputable def c4822M : Machine 4 := unpackMachine4 16696791217
noncomputable def c4822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3f83fefff8ffd0fc83f100c00f133f7c3e
noncomputable def c4822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4822t⟩
theorem c4822t_closed : every (GhostNGram.checkLocal c4822M c4822S 1) c4822t.values = true := by
  decide +kernel
noncomputable def c4822 : VerifiedNonhalting4 := ⟨c4822M,
  GhostNGram.check_neverHalts c4822M c4822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4822t_closed)⟩
noncomputable def c4823M : Machine 4 := unpackMachine4 17080799217
noncomputable def c4823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8ffd0fc8cfd00c033003c43fd
noncomputable def c4823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe33fbcfe3ff83c3
noncomputable def c4823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c4823tl c4823tr
noncomputable def c4823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4823t⟩
theorem c4823tl_closed : every (GhostNGram.checkLocal c4823M c4823S 1) c4823tl.values = true := by
  decide +kernel
theorem c4823tr_closed : every (GhostNGram.checkLocal c4823M c4823S 1) c4823tr.values = true := by
  decide +kernel
theorem c4823t_closed : every (GhostNGram.checkLocal c4823M c4823S 1) c4823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c4823tl c4823tr (by decide +kernel) c4823tl_closed c4823tr_closed
noncomputable def c4823 : VerifiedNonhalting4 := ⟨c4823M,
  GhostNGram.check_neverHalts c4823M c4823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4823t_closed)⟩
noncomputable def c4824M : Machine 4 := unpackMachine4 17720799217
noncomputable def c4824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83fd3ff43f100c03f003c4cfd
noncomputable def c4824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe33fbcfe3ff83f3
noncomputable def c4824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4824tl c4824tr
noncomputable def c4824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4824t⟩
theorem c4824tl_closed : every (GhostNGram.checkLocal c4824M c4824S 1) c4824tl.values = true := by
  decide +kernel
theorem c4824tr_closed : every (GhostNGram.checkLocal c4824M c4824S 1) c4824tr.values = true := by
  decide +kernel
theorem c4824t_closed : every (GhostNGram.checkLocal c4824M c4824S 1) c4824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4824tl c4824tr (by decide +kernel) c4824tl_closed c4824tr_closed
noncomputable def c4824 : VerifiedNonhalting4 := ⟨c4824M,
  GhostNGram.check_neverHalts c4824M c4824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4824t_closed)⟩
noncomputable def c4825M : Machine 4 := unpackMachine4 16699847217
noncomputable def c4825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe3ffbffef0f8cfe00c00f10fcbcfe
noncomputable def c4825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4825t⟩
theorem c4825t_closed : every (GhostNGram.checkLocal c4825M c4825S 1) c4825t.values = true := by
  decide +kernel
noncomputable def c4825 : VerifiedNonhalting4 := ⟨c4825M,
  GhostNGram.check_neverHalts c4825M c4825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4825t_closed)⟩
noncomputable def c4826M : Machine 4 := unpackMachine4 16703047217
noncomputable def c4826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x3c3e33fc03003c43f2
noncomputable def c4826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4826t⟩
theorem c4826t_closed : every (GhostNGram.checkLocal c4826M c4826S 1) c4826t.values = true := by
  decide +kernel
noncomputable def c4826 : VerifiedNonhalting4 := ⟨c4826M,
  GhostNGram.check_neverHalts c4826M c4826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4826t_closed)⟩
noncomputable def c4827M : Machine 4 := unpackMachine4 17992663217
noncomputable def c4827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f200340cdc3370f133c403100c303003c7cf1
noncomputable def c4827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff00cc3ff0ff3ce3f3bff2cfc8ff20f3bfce
noncomputable def c4827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4827tl c4827tr
noncomputable def c4827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4827t⟩
theorem c4827tl_closed : every (GhostNGram.checkLocal c4827M c4827S 1) c4827tl.values = true := by
  decide +kernel
theorem c4827tr_closed : every (GhostNGram.checkLocal c4827M c4827S 1) c4827tr.values = true := by
  decide +kernel
theorem c4827t_closed : every (GhostNGram.checkLocal c4827M c4827S 1) c4827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4827tl c4827tr (by decide +kernel) c4827tl_closed c4827tr_closed
noncomputable def c4827 : VerifiedNonhalting4 := ⟨c4827M,
  GhostNGram.check_neverHalts c4827M c4827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4827t_closed)⟩
noncomputable def c4828M : Machine 4 := unpackMachine4 17992671217
noncomputable def c4828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f203370cd03cb0f133c403100c303003c7cf1
noncomputable def c4828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff00cc3ff0ff3ce3f3800e3fcbff20f3bfce
noncomputable def c4828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4828tl c4828tr
noncomputable def c4828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4828t⟩
theorem c4828tl_closed : every (GhostNGram.checkLocal c4828M c4828S 1) c4828tl.values = true := by
  decide +kernel
theorem c4828tr_closed : every (GhostNGram.checkLocal c4828M c4828S 1) c4828tr.values = true := by
  decide +kernel
theorem c4828t_closed : every (GhostNGram.checkLocal c4828M c4828S 1) c4828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4828tl c4828tr (by decide +kernel) c4828tl_closed c4828tr_closed
noncomputable def c4828 : VerifiedNonhalting4 := ⟨c4828M,
  GhostNGram.check_neverHalts c4828M c4828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4828t_closed)⟩
noncomputable def c4829M : Machine 4 := unpackMachine4 17992679217
noncomputable def c4829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc80cdc3343f2c3c4cf100c303003c7cf1
noncomputable def c4829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc03ff0fccffff38c030f3b3ce3f3bc03
noncomputable def c4829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4829tl c4829tr
noncomputable def c4829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4829t⟩
theorem c4829tl_closed : every (GhostNGram.checkLocal c4829M c4829S 1) c4829tl.values = true := by
  decide +kernel
theorem c4829tr_closed : every (GhostNGram.checkLocal c4829M c4829S 1) c4829tr.values = true := by
  decide +kernel
theorem c4829t_closed : every (GhostNGram.checkLocal c4829M c4829S 1) c4829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4829tl c4829tr (by decide +kernel) c4829tl_closed c4829tr_closed
noncomputable def c4829 : VerifiedNonhalting4 := ⟨c4829M,
  GhostNGram.check_neverHalts c4829M c4829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4829t_closed)⟩
noncomputable def c4830M : Machine 4 := unpackMachine4 17992703217
noncomputable def c4830tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3be438b22c0ef9318c8b03be516322c0ef9006c8b000000000601eb400001803be4000e2c0ef90d8c8b0
noncomputable def c4830tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3be518c62c0ef90e318b03be4c8c62c0ef931918b03be518b22c0ef900718b03be436462c0ef945918b0
noncomputable def c4830tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028965714096) c4830tlll c4830tllr
noncomputable def c4830tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1df18c73240778e31cc901dec8c7324077b191cc93bd6000f2840778071cc901de3647324077c591cc9
noncomputable def c4830tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2918b197400a0e2c65d0028c8b197400a318c65d00011632f4407d006c65d0028363197400a458c65d
noncomputable def c4830tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51956689) c4830tlrl c4830tlrr
noncomputable def c4830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4830tll c4830tlr
noncomputable def c4830trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1de01b2fa407d323166501f518c599407d459166501f401c599407d0d9166501f4c64599407d0e31665
noncomputable def c4830trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1de01e74b80003197a1e0001165e8780000065382000e38b2fa4003b22cbe9000f18b2fa40003197382
noncomputable def c4830trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 953732073) c4830trll c4830trlr
noncomputable def c4830trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf1631f7c0038d8c7df000ec631f7c077b22c93301df16324cc0778e2c93301df18b24cc0778d8c933000e000de5c077806c9333bd6000100c0038e39d3e000ec8e74f8003c639d3e01de000163c077b18c933
noncomputable def c4830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 953777470) c4830trl c4830trr
noncomputable def c4830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029986858597) c4830tl c4830tr
noncomputable def c4830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x8c62c8c4718c59163223644038c62c645838b22c6318c1b1801b00018000), (unpackWindows 4 3 5 0x1de77ac0038000), c4830t⟩
theorem c4830tlll_closed : every (GhostNGram.checkLocal c4830M c4830S 2) c4830tlll.values = true := by
  decide +kernel
theorem c4830tllr_closed : every (GhostNGram.checkLocal c4830M c4830S 2) c4830tllr.values = true := by
  decide +kernel
theorem c4830tll_closed : every (GhostNGram.checkLocal c4830M c4830S 2) c4830tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028965714096) c4830tlll c4830tllr (by decide +kernel) c4830tlll_closed c4830tllr_closed
theorem c4830tlrl_closed : every (GhostNGram.checkLocal c4830M c4830S 2) c4830tlrl.values = true := by
  decide +kernel
theorem c4830tlrr_closed : every (GhostNGram.checkLocal c4830M c4830S 2) c4830tlrr.values = true := by
  decide +kernel
theorem c4830tlr_closed : every (GhostNGram.checkLocal c4830M c4830S 2) c4830tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51956689) c4830tlrl c4830tlrr (by decide +kernel) c4830tlrl_closed c4830tlrr_closed
theorem c4830tl_closed : every (GhostNGram.checkLocal c4830M c4830S 2) c4830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4830tll c4830tlr (by decide +kernel) c4830tll_closed c4830tlr_closed
theorem c4830trll_closed : every (GhostNGram.checkLocal c4830M c4830S 2) c4830trll.values = true := by
  decide +kernel
theorem c4830trlr_closed : every (GhostNGram.checkLocal c4830M c4830S 2) c4830trlr.values = true := by
  decide +kernel
theorem c4830trl_closed : every (GhostNGram.checkLocal c4830M c4830S 2) c4830trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 953732073) c4830trll c4830trlr (by decide +kernel) c4830trll_closed c4830trlr_closed
theorem c4830trr_closed : every (GhostNGram.checkLocal c4830M c4830S 2) c4830trr.values = true := by
  decide +kernel
theorem c4830tr_closed : every (GhostNGram.checkLocal c4830M c4830S 2) c4830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 953777470) c4830trl c4830trr (by decide +kernel) c4830trl_closed c4830trr_closed
theorem c4830t_closed : every (GhostNGram.checkLocal c4830M c4830S 2) c4830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029986858597) c4830tl c4830tr (by decide +kernel) c4830tl_closed c4830tr_closed
noncomputable def c4830 : VerifiedNonhalting4 := ⟨c4830M,
  GhostNGram.check_neverHalts c4830M c4830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4830t_closed)⟩
noncomputable def c4831M : Machine 4 := unpackMachine4 17992719217
noncomputable def c4831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd3fc7cf10fc7ff103c43f0cfc00f000c3030c3c0cf1
noncomputable def c4831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fff03f0ffcff0c0ffcef00c3cecf343f23f38f03
noncomputable def c4831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4831tl c4831tr
noncomputable def c4831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4831t⟩
theorem c4831tl_closed : every (GhostNGram.checkLocal c4831M c4831S 1) c4831tl.values = true := by
  decide +kernel
theorem c4831tr_closed : every (GhostNGram.checkLocal c4831M c4831S 1) c4831tr.values = true := by
  decide +kernel
theorem c4831t_closed : every (GhostNGram.checkLocal c4831M c4831S 1) c4831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4831tl c4831tr (by decide +kernel) c4831tl_closed c4831tr_closed
noncomputable def c4831 : VerifiedNonhalting4 := ⟨c4831M,
  GhostNGram.check_neverHalts c4831M c4831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4831t_closed)⟩
noncomputable def c4832M : Machine 4 := unpackMachine4 17992743217
noncomputable def c4832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f43f230f403dc0f40fd33c40f1c3c4c3100c3030f0c7cf1
noncomputable def c4832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff00cfceff3bc3f0f38ccef3380ce3fcbff2c33b3ce
noncomputable def c4832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4832tl c4832tr
noncomputable def c4832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4832t⟩
theorem c4832tl_closed : every (GhostNGram.checkLocal c4832M c4832S 1) c4832tl.values = true := by
  decide +kernel
theorem c4832tr_closed : every (GhostNGram.checkLocal c4832M c4832S 1) c4832tr.values = true := by
  decide +kernel
theorem c4832t_closed : every (GhostNGram.checkLocal c4832M c4832S 1) c4832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4832tl c4832tr (by decide +kernel) c4832tl_closed c4832tr_closed
noncomputable def c4832 : VerifiedNonhalting4 := ⟨c4832M,
  GhostNGram.check_neverHalts c4832M c4832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4832t_closed)⟩
noncomputable def c4833M : Machine 4 := unpackMachine4 17992751217
noncomputable def c4833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f203f70fd33cb0f133c703100c303003c7cf1
noncomputable def c4833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fffcef00fc3f0f3b3ce3fcbff23038fce
noncomputable def c4833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4833tl c4833tr
noncomputable def c4833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4833t⟩
theorem c4833tl_closed : every (GhostNGram.checkLocal c4833M c4833S 1) c4833tl.values = true := by
  decide +kernel
theorem c4833tr_closed : every (GhostNGram.checkLocal c4833M c4833S 1) c4833tr.values = true := by
  decide +kernel
theorem c4833t_closed : every (GhostNGram.checkLocal c4833M c4833S 1) c4833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4833tl c4833tr (by decide +kernel) c4833tl_closed c4833tr_closed
noncomputable def c4833 : VerifiedNonhalting4 := ⟨c4833M,
  GhostNGram.check_neverHalts c4833M c4833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4833t_closed)⟩
noncomputable def c4834M : Machine 4 := unpackMachine4 17992759217
noncomputable def c4834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80fdc3f43f2c3c4cf100c303003c7cf1
noncomputable def c4834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff3f3bfceffc83cecf3bc03
noncomputable def c4834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4834tl c4834tr
noncomputable def c4834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4834t⟩
theorem c4834tl_closed : every (GhostNGram.checkLocal c4834M c4834S 1) c4834tl.values = true := by
  decide +kernel
theorem c4834tr_closed : every (GhostNGram.checkLocal c4834M c4834S 1) c4834tr.values = true := by
  decide +kernel
theorem c4834t_closed : every (GhostNGram.checkLocal c4834M c4834S 1) c4834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4834tl c4834tr (by decide +kernel) c4834tl_closed c4834tr_closed
noncomputable def c4834 : VerifiedNonhalting4 := ⟨c4834M,
  GhostNGram.check_neverHalts c4834M c4834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4834t_closed)⟩
noncomputable def c4835M : Machine 4 := unpackMachine4 17992783217
noncomputable def c4835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0ff4ff1ffc40fd33c7cf100c303003c43f1
noncomputable def c4835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffff3bc030fc83ce3f3bc3f
noncomputable def c4835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c4835tl c4835tr
noncomputable def c4835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4835t⟩
theorem c4835tl_closed : every (GhostNGram.checkLocal c4835M c4835S 1) c4835tl.values = true := by
  decide +kernel
theorem c4835tr_closed : every (GhostNGram.checkLocal c4835M c4835S 1) c4835tr.values = true := by
  decide +kernel
theorem c4835t_closed : every (GhostNGram.checkLocal c4835M c4835S 1) c4835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c4835tl c4835tr (by decide +kernel) c4835tl_closed c4835tr_closed
noncomputable def c4835 : VerifiedNonhalting4 := ⟨c4835M,
  GhostNGram.check_neverHalts c4835M c4835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4835t_closed)⟩
noncomputable def c4836M : Machine 4 := unpackMachine4 17992791217
noncomputable def c4836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80fdc3f4cf100c303003c7cf1
noncomputable def c4836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fffceffc83ce3f3bc03
noncomputable def c4836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4836tl c4836tr
noncomputable def c4836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4836t⟩
theorem c4836tl_closed : every (GhostNGram.checkLocal c4836M c4836S 1) c4836tl.values = true := by
  decide +kernel
theorem c4836tr_closed : every (GhostNGram.checkLocal c4836M c4836S 1) c4836tr.values = true := by
  decide +kernel
theorem c4836t_closed : every (GhostNGram.checkLocal c4836M c4836S 1) c4836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4836tl c4836tr (by decide +kernel) c4836tl_closed c4836tr_closed
noncomputable def c4836 : VerifiedNonhalting4 := ⟨c4836M,
  GhostNGram.check_neverHalts c4836M c4836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4836t_closed)⟩
noncomputable def c4837M : Machine 4 := unpackMachine4 17995847217
noncomputable def c4837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffc80320fcb3f2c3c4cf100c303003c7cf1
noncomputable def c4837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc03f00fc3fcf38fce033b0ce0f3bfce
noncomputable def c4837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4837tl c4837tr
noncomputable def c4837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4837t⟩
theorem c4837tl_closed : every (GhostNGram.checkLocal c4837M c4837S 1) c4837tl.values = true := by
  decide +kernel
theorem c4837tr_closed : every (GhostNGram.checkLocal c4837M c4837S 1) c4837tr.values = true := by
  decide +kernel
theorem c4837t_closed : every (GhostNGram.checkLocal c4837M c4837S 1) c4837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4837tl c4837tr (by decide +kernel) c4837tl_closed c4837tr_closed
noncomputable def c4837 : VerifiedNonhalting4 := ⟨c4837M,
  GhostNGram.check_neverHalts c4837M c4837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4837t_closed)⟩
noncomputable def c4838M : Machine 4 := unpackMachine4 17999047217
noncomputable def c4838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c4cf100c303003c7cf1
noncomputable def c4838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccfff00cc3fcf38fceff3bc3f
noncomputable def c4838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c4838tl c4838tr
noncomputable def c4838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4838t⟩
theorem c4838tl_closed : every (GhostNGram.checkLocal c4838M c4838S 1) c4838tl.values = true := by
  decide +kernel
theorem c4838tr_closed : every (GhostNGram.checkLocal c4838M c4838S 1) c4838tr.values = true := by
  decide +kernel
theorem c4838t_closed : every (GhostNGram.checkLocal c4838M c4838S 1) c4838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c4838tl c4838tr (by decide +kernel) c4838tl_closed c4838tr_closed
noncomputable def c4838 : VerifiedNonhalting4 := ⟨c4838M,
  GhostNGram.check_neverHalts c4838M c4838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4838t_closed)⟩
noncomputable def c4839M : Machine 4 := unpackMachine4 18005447237
noncomputable def c4839tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1c00df9225c7142930037e48971735c51f6d160f281d735c0037db511215cd7000df6d44450a50a0000000c00000001f6d1603000000000000000c0075cd200000003004d73480000000c01c50a50000000a0c
noncomputable def c4839tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x215cd71b4583d1510000070037db4624a4d73400000df2171429400000344a475cd71b4583d1510000000000031404000001b4580c50135c50a00000351f000078800037db9050a4e20000df6e4001d73400000df21
noncomputable def c4839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1672459440432335468) c4839tll c4839tlr
noncomputable def c4839trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1d7340000008032935cd000000200cd714280003453520075cd4583d185c8d85735160f461720001d70000df90d942935c00037e4360000000000c51c080000011603147020000000df6d16078d7142837db4584e
noncomputable def c4839trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x3615cd0df6d1718c75cd85b4583d7478573616d160f5d1c01d73437db45c630000076d16035c5d73615df6d160d3f50a4d7000000343c00075df6d160d0f0000070000035c5dc50a4c00000d747
noncomputable def c4839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 129467494173967) c4839trl c4839trr
noncomputable def c4839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2040311775973790089) c4839tl c4839tr
noncomputable def c4839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 6 0xdf0037db7db4580df6d16d160f6d1603000003000000), (unpackWindows 16 4 6 0x8573611d736185735c1d735c5cd85750a4d70001d75cd7147142947142933615cd2935cd0075cd35c50a000007000000), c4839t⟩
theorem c4839tll_closed : every (GhostNGram.checkLocal c4839M c4839S 3) c4839tll.values = true := by
  decide +kernel
theorem c4839tlr_closed : every (GhostNGram.checkLocal c4839M c4839S 3) c4839tlr.values = true := by
  decide +kernel
theorem c4839tl_closed : every (GhostNGram.checkLocal c4839M c4839S 3) c4839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1672459440432335468) c4839tll c4839tlr (by decide +kernel) c4839tll_closed c4839tlr_closed
theorem c4839trl_closed : every (GhostNGram.checkLocal c4839M c4839S 3) c4839trl.values = true := by
  decide +kernel
theorem c4839trr_closed : every (GhostNGram.checkLocal c4839M c4839S 3) c4839trr.values = true := by
  decide +kernel
theorem c4839tr_closed : every (GhostNGram.checkLocal c4839M c4839S 3) c4839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 129467494173967) c4839trl c4839trr (by decide +kernel) c4839trl_closed c4839trr_closed
theorem c4839t_closed : every (GhostNGram.checkLocal c4839M c4839S 3) c4839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2040311775973790089) c4839tl c4839tr (by decide +kernel) c4839tl_closed c4839tr_closed
noncomputable def c4839 : VerifiedNonhalting4 := ⟨c4839M,
  GhostNGram.check_neverHalts c4839M c4839S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4839t_closed)⟩
noncomputable def c4840M : Machine 4 := unpackMachine4 18005447257
noncomputable def c4840tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc80ff230fc7f0f100fc7c3f1003c4ff0cffc300f0c000c3c0300fc30f0f1
noncomputable def c4840tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3fffc3fc30ff3c3fc33ff3c0fff3cefc00c33ce3ffcbfff23cf3bf03f
noncomputable def c4840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c4840tl c4840tr
noncomputable def c4840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4840t⟩
theorem c4840tl_closed : every (GhostNGram.checkLocal c4840M c4840S 2) c4840tl.values = true := by
  decide +kernel
theorem c4840tr_closed : every (GhostNGram.checkLocal c4840M c4840S 2) c4840tr.values = true := by
  decide +kernel
theorem c4840t_closed : every (GhostNGram.checkLocal c4840M c4840S 2) c4840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c4840tl c4840tr (by decide +kernel) c4840tl_closed c4840tr_closed
noncomputable def c4840 : VerifiedNonhalting4 := ⟨c4840M,
  GhostNGram.check_neverHalts c4840M c4840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4840t_closed)⟩
noncomputable def c4841M : Machine 4 := unpackMachine4 18005447277
noncomputable def c4841tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f13c3c7ff0ccfc30ff0c003c4cf0cf3c300f0c000c3c030c3c303f0c
noncomputable def c4841tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ff30fffcf3bf0033c0fc33ceccf38c3f200fcb03f2f0fc8f3ce
noncomputable def c4841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c4841tl c4841tr
noncomputable def c4841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4841t⟩
theorem c4841tl_closed : every (GhostNGram.checkLocal c4841M c4841S 2) c4841tl.values = true := by
  decide +kernel
theorem c4841tr_closed : every (GhostNGram.checkLocal c4841M c4841S 2) c4841tr.values = true := by
  decide +kernel
theorem c4841t_closed : every (GhostNGram.checkLocal c4841M c4841S 2) c4841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c4841tl c4841tr (by decide +kernel) c4841tl_closed c4841tr_closed
noncomputable def c4841 : VerifiedNonhalting4 := ⟨c4841M,
  GhostNGram.check_neverHalts c4841M c4841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4841t_closed)⟩
noncomputable def c4842M : Machine 4 := unpackMachine4 18005447297
noncomputable def c4842tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26ba36fa6c03e283be9b01f8a0efa6c082e8dbe9b020ba0efa6c0000000006020b400001809ad000006026ba0efa6c0
noncomputable def c4842tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ef7b6fac4c000edbeb130077b6fac4c3bdedbeb130ef78efac4c7e28dbe9b000038efac4c01de3beb131ef78efac4c
noncomputable def c4842tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1067893892800) c4842tlll c4842tllr
noncomputable def c4842tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29058003ba13e297d36171f8a5f4d85c0000000ca060ba5f4d85c9ae8000e170f8a000385c7e28000e1726ba5f4d85c
noncomputable def c4842tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17480077d2e3bf17d36f45efc5f4dbd100000194e09f35df4dbd17cd6000ee86905df4dbd13cd77d36f4407c5f4dbd1
noncomputable def c4842tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045153463201) c4842tlrl c4842tlrr
noncomputable def c4842tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248952264796) c4842tll c4842tlr
noncomputable def c4842trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e9b77e201e7a6df4b8ef9e9b7d2e7be7a6df4b974869b7d2e01e601df4b8ef98077d2e7be601df4bb14869b7d2e
noncomputable def c4842trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17480efa5b7c520000163c079800058f000e000e65cf3580004033bdfa6ddf89ef7e9b77e2a416000100d748000058f
noncomputable def c4842trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32188889058) c4842trll c4842trlr
noncomputable def c4842trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ef7df4d9df7be6dbe96dc077df4d9df3bdf7d3677f14836fa5b73be63be96ddef98efa5b75d20dbe96dcef9b6fa5b7
noncomputable def c4842trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1efc69b7a6b7cd7a6de9ac07c69b7a6b3bf1a6de9adefc0077a6b7cd601de9ac07c0077a6b3bf001de9ae905e9b7a6b
noncomputable def c4842trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2818975431275) c4842trrl c4842trrr
noncomputable def c4842tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3386597418423) c4842trl c4842trr
noncomputable def c4842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3386582203694) c4842tl c4842tr
noncomputable def c4842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xdbe877d69b700ef7d340018000), (unpackWindows 20 3 5 0x7bf077e007c3f143e2935d20ba3df33be603cf1482e907bde77bc077be6b3cd7482c0038000), c4842t⟩
theorem c4842tlll_closed : every (GhostNGram.checkLocal c4842M c4842S 2) c4842tlll.values = true := by
  decide +kernel
theorem c4842tllr_closed : every (GhostNGram.checkLocal c4842M c4842S 2) c4842tllr.values = true := by
  decide +kernel
theorem c4842tll_closed : every (GhostNGram.checkLocal c4842M c4842S 2) c4842tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1067893892800) c4842tlll c4842tllr (by decide +kernel) c4842tlll_closed c4842tllr_closed
theorem c4842tlrl_closed : every (GhostNGram.checkLocal c4842M c4842S 2) c4842tlrl.values = true := by
  decide +kernel
theorem c4842tlrr_closed : every (GhostNGram.checkLocal c4842M c4842S 2) c4842tlrr.values = true := by
  decide +kernel
theorem c4842tlr_closed : every (GhostNGram.checkLocal c4842M c4842S 2) c4842tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045153463201) c4842tlrl c4842tlrr (by decide +kernel) c4842tlrl_closed c4842tlrr_closed
theorem c4842tl_closed : every (GhostNGram.checkLocal c4842M c4842S 2) c4842tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248952264796) c4842tll c4842tlr (by decide +kernel) c4842tll_closed c4842tlr_closed
theorem c4842trll_closed : every (GhostNGram.checkLocal c4842M c4842S 2) c4842trll.values = true := by
  decide +kernel
theorem c4842trlr_closed : every (GhostNGram.checkLocal c4842M c4842S 2) c4842trlr.values = true := by
  decide +kernel
theorem c4842trl_closed : every (GhostNGram.checkLocal c4842M c4842S 2) c4842trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32188889058) c4842trll c4842trlr (by decide +kernel) c4842trll_closed c4842trlr_closed
theorem c4842trrl_closed : every (GhostNGram.checkLocal c4842M c4842S 2) c4842trrl.values = true := by
  decide +kernel
theorem c4842trrr_closed : every (GhostNGram.checkLocal c4842M c4842S 2) c4842trrr.values = true := by
  decide +kernel
theorem c4842trr_closed : every (GhostNGram.checkLocal c4842M c4842S 2) c4842trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2818975431275) c4842trrl c4842trrr (by decide +kernel) c4842trrl_closed c4842trrr_closed
theorem c4842tr_closed : every (GhostNGram.checkLocal c4842M c4842S 2) c4842tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3386597418423) c4842trl c4842trr (by decide +kernel) c4842trl_closed c4842trr_closed
theorem c4842t_closed : every (GhostNGram.checkLocal c4842M c4842S 2) c4842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3386582203694) c4842tl c4842tr (by decide +kernel) c4842tl_closed c4842tr_closed
noncomputable def c4842 : VerifiedNonhalting4 := ⟨c4842M,
  GhostNGram.check_neverHalts c4842M c4842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4842t_closed)⟩
noncomputable def c4843M : Machine 4 := unpackMachine4 18005447337
noncomputable def c4843tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a432813c56000ea862b70eb86d88adcdae1b60000000328100015c5a4700038eb8b44000000006022b4000018000018b48600003b6b8b44
noncomputable def c4843tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c575c59d2c078e2d258f000e000e25c003da4389701e386d70b8f15800040300000194e08000486538201e201d70b8078800058f
noncomputable def c4843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036654795449) c4843tl c4843tr
noncomputable def c4843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b5c0eb8ae2d86d403ae2d2ae1b690c0018000), (unpackWindows 4 3 5 0x1e278ac0038000), c4843t⟩
theorem c4843tl_closed : every (GhostNGram.checkLocal c4843M c4843S 2) c4843tl.values = true := by
  decide +kernel
theorem c4843tr_closed : every (GhostNGram.checkLocal c4843M c4843S 2) c4843tr.values = true := by
  decide +kernel
theorem c4843t_closed : every (GhostNGram.checkLocal c4843M c4843S 2) c4843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036654795449) c4843tl c4843tr (by decide +kernel) c4843tl_closed c4843tr_closed
noncomputable def c4843 : VerifiedNonhalting4 := ⟨c4843M,
  GhostNGram.check_neverHalts c4843M c4843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4843t_closed)⟩
noncomputable def c4844M : Machine 4 := unpackMachine4 18005447377
noncomputable def c4844tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0c3000cc030c0cccc30f000c30300cc33f0
noncomputable def c4844tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbcf13fc7ff1cf300f13c33f0cc330cf1
noncomputable def c4844tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c4844tll c4844tlr
noncomputable def c4844trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce300fc0e0f38fce0fc800ef0c8f32fcc8c0e
noncomputable def c4844trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffff0fc3f3c0ff03f30ff3f
noncomputable def c4844tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c4844trl c4844trr
noncomputable def c4844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4844tl c4844tr
noncomputable def c4844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4844t⟩
theorem c4844tll_closed : every (GhostNGram.checkLocal c4844M c4844S 1) c4844tll.values = true := by
  decide +kernel
theorem c4844tlr_closed : every (GhostNGram.checkLocal c4844M c4844S 1) c4844tlr.values = true := by
  decide +kernel
theorem c4844tl_closed : every (GhostNGram.checkLocal c4844M c4844S 1) c4844tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c4844tll c4844tlr (by decide +kernel) c4844tll_closed c4844tlr_closed
theorem c4844trl_closed : every (GhostNGram.checkLocal c4844M c4844S 1) c4844trl.values = true := by
  decide +kernel
theorem c4844trr_closed : every (GhostNGram.checkLocal c4844M c4844S 1) c4844trr.values = true := by
  decide +kernel
theorem c4844tr_closed : every (GhostNGram.checkLocal c4844M c4844S 1) c4844tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c4844trl c4844trr (by decide +kernel) c4844trl_closed c4844trr_closed
theorem c4844t_closed : every (GhostNGram.checkLocal c4844M c4844S 1) c4844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4844tl c4844tr (by decide +kernel) c4844tl_closed c4844tr_closed
noncomputable def c4844 : VerifiedNonhalting4 := ⟨c4844M,
  GhostNGram.check_neverHalts c4844M c4844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4844t_closed)⟩
noncomputable def c4845M : Machine 4 := unpackMachine4 18005447397
noncomputable def c4845tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330ccfc300c0c3333000c30300cc30f0
noncomputable def c4845tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf13fc40f1fc330cccf30cf1
noncomputable def c4845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c4845tll c4845tlr
noncomputable def c4845trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f00cf03fc0c0030f38fceff38c03
noncomputable def c4845trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f00fcc3ff0fccff
noncomputable def c4845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c4845trl c4845trr
noncomputable def c4845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4845tl c4845tr
noncomputable def c4845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4845t⟩
theorem c4845tll_closed : every (GhostNGram.checkLocal c4845M c4845S 1) c4845tll.values = true := by
  decide +kernel
theorem c4845tlr_closed : every (GhostNGram.checkLocal c4845M c4845S 1) c4845tlr.values = true := by
  decide +kernel
theorem c4845tl_closed : every (GhostNGram.checkLocal c4845M c4845S 1) c4845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c4845tll c4845tlr (by decide +kernel) c4845tll_closed c4845tlr_closed
theorem c4845trl_closed : every (GhostNGram.checkLocal c4845M c4845S 1) c4845trl.values = true := by
  decide +kernel
theorem c4845trr_closed : every (GhostNGram.checkLocal c4845M c4845S 1) c4845trr.values = true := by
  decide +kernel
theorem c4845tr_closed : every (GhostNGram.checkLocal c4845M c4845S 1) c4845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c4845trl c4845trr (by decide +kernel) c4845trl_closed c4845trr_closed
theorem c4845t_closed : every (GhostNGram.checkLocal c4845M c4845S 1) c4845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4845tl c4845tr (by decide +kernel) c4845tl_closed c4845tr_closed
noncomputable def c4845 : VerifiedNonhalting4 := ⟨c4845M,
  GhostNGram.check_neverHalts c4845M c4845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4845t_closed)⟩
noncomputable def c4846M : Machine 4 := unpackMachine4 18005447477
noncomputable def c4846tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f20cfc800f13c3c7f0f10fcf0ff3c000c3c03003cf3ff3c
noncomputable def c4846tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff03f0c3fcf0fffcf3bf003fcfc833ce3cf38f03f
noncomputable def c4846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c4846tl c4846tr
noncomputable def c4846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4846t⟩
theorem c4846tl_closed : every (GhostNGram.checkLocal c4846M c4846S 2) c4846tl.values = true := by
  decide +kernel
theorem c4846tr_closed : every (GhostNGram.checkLocal c4846M c4846S 2) c4846tr.values = true := by
  decide +kernel
theorem c4846t_closed : every (GhostNGram.checkLocal c4846M c4846S 2) c4846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c4846tl c4846tr (by decide +kernel) c4846tl_closed c4846tr_closed
noncomputable def c4846 : VerifiedNonhalting4 := ⟨c4846M,
  GhostNGram.check_neverHalts c4846M c4846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4846t_closed)⟩
noncomputable def c4847M : Machine 4 := unpackMachine4 18005447497
noncomputable def c4847tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c7f0f1f03f3ff3c303f000f1cfcf3cf3c0fcf00f3c000c3c03033cf0ff3c
noncomputable def c4847tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03f0c3fff3c3ccf0cf3c3cc0fcf003fc00cf3ce0cf3b33cefcf3833c3
noncomputable def c4847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c4847tl c4847tr
noncomputable def c4847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4847t⟩
theorem c4847tl_closed : every (GhostNGram.checkLocal c4847M c4847S 2) c4847tl.values = true := by
  decide +kernel
theorem c4847tr_closed : every (GhostNGram.checkLocal c4847M c4847S 2) c4847tr.values = true := by
  decide +kernel
theorem c4847t_closed : every (GhostNGram.checkLocal c4847M c4847S 2) c4847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c4847tl c4847tr (by decide +kernel) c4847tl_closed c4847tr_closed
noncomputable def c4847 : VerifiedNonhalting4 := ⟨c4847M,
  GhostNGram.check_neverHalts c4847M c4847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4847t_closed)⟩
noncomputable def c4848M : Machine 4 := unpackMachine4 18005447577
noncomputable def c4848tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf303c0cf333cccc30f000c30300cc33f0
noncomputable def c4848tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbff103c8cf233c7cf1c3f33fc03c4ff1
noncomputable def c4848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c4848tll c4848tlr
noncomputable def c4848trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cfceff3bc03333bcce3fcbff203383ce
noncomputable def c4848trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fff0cc3ff0fff3f
noncomputable def c4848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c4848trl c4848trr
noncomputable def c4848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4848tl c4848tr
noncomputable def c4848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4848t⟩
theorem c4848tll_closed : every (GhostNGram.checkLocal c4848M c4848S 1) c4848tll.values = true := by
  decide +kernel
theorem c4848tlr_closed : every (GhostNGram.checkLocal c4848M c4848S 1) c4848tlr.values = true := by
  decide +kernel
theorem c4848tl_closed : every (GhostNGram.checkLocal c4848M c4848S 1) c4848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c4848tll c4848tlr (by decide +kernel) c4848tll_closed c4848tlr_closed
theorem c4848trl_closed : every (GhostNGram.checkLocal c4848M c4848S 1) c4848trl.values = true := by
  decide +kernel
theorem c4848trr_closed : every (GhostNGram.checkLocal c4848M c4848S 1) c4848trr.values = true := by
  decide +kernel
theorem c4848tr_closed : every (GhostNGram.checkLocal c4848M c4848S 1) c4848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c4848trl c4848trr (by decide +kernel) c4848trl_closed c4848trr_closed
theorem c4848t_closed : every (GhostNGram.checkLocal c4848M c4848S 1) c4848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4848tl c4848tr (by decide +kernel) c4848tl_closed c4848tr_closed
noncomputable def c4848 : VerifiedNonhalting4 := ⟨c4848M,
  GhostNGram.check_neverHalts c4848M c4848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4848t_closed)⟩
noncomputable def c4849M : Machine 4 := unpackMachine4 18005447597
noncomputable def c4849tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccfc003cc0f333000c30300cc30f0
noncomputable def c4849tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff133c7cf13fc73fc3cf3f3cc3f00f1
noncomputable def c4849tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c4849tll c4849tlr
noncomputable def c4849trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3030ccc3f30fc030f38fceff3bf03
noncomputable def c4849trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffff3f30ffc3f3cfc0ff
noncomputable def c4849tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c4849trl c4849trr
noncomputable def c4849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4849tl c4849tr
noncomputable def c4849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4849t⟩
theorem c4849tll_closed : every (GhostNGram.checkLocal c4849M c4849S 1) c4849tll.values = true := by
  decide +kernel
theorem c4849tlr_closed : every (GhostNGram.checkLocal c4849M c4849S 1) c4849tlr.values = true := by
  decide +kernel
theorem c4849tl_closed : every (GhostNGram.checkLocal c4849M c4849S 1) c4849tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c4849tll c4849tlr (by decide +kernel) c4849tll_closed c4849tlr_closed
theorem c4849trl_closed : every (GhostNGram.checkLocal c4849M c4849S 1) c4849trl.values = true := by
  decide +kernel
theorem c4849trr_closed : every (GhostNGram.checkLocal c4849M c4849S 1) c4849trr.values = true := by
  decide +kernel
theorem c4849tr_closed : every (GhostNGram.checkLocal c4849M c4849S 1) c4849tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c4849trl c4849trr (by decide +kernel) c4849trl_closed c4849trr_closed
theorem c4849t_closed : every (GhostNGram.checkLocal c4849M c4849S 1) c4849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4849tl c4849tr (by decide +kernel) c4849tl_closed c4849tr_closed
noncomputable def c4849 : VerifiedNonhalting4 := ⟨c4849M,
  GhostNGram.check_neverHalts c4849M c4849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4849t_closed)⟩
noncomputable def c4850M : Machine 4 := unpackMachine4 18008663217
noncomputable def c4850tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc80ff23fc340f0d0fc37ff0d30fc7f0f100fc400f1000c3c0303c3c7c3f1
noncomputable def c4850tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3fffc3fc30ff3c3fc33ff3c0fff3cefc00c33ce3ffcbfff23cf3bf03f
noncomputable def c4850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c4850tl c4850tr
noncomputable def c4850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4850t⟩
theorem c4850tl_closed : every (GhostNGram.checkLocal c4850M c4850S 2) c4850tl.values = true := by
  decide +kernel
theorem c4850tr_closed : every (GhostNGram.checkLocal c4850M c4850S 2) c4850tr.values = true := by
  decide +kernel
theorem c4850t_closed : every (GhostNGram.checkLocal c4850M c4850S 2) c4850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c4850tl c4850tr (by decide +kernel) c4850tl_closed c4850tr_closed
noncomputable def c4850 : VerifiedNonhalting4 := ⟨c4850M,
  GhostNGram.check_neverHalts c4850M c4850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4850t_closed)⟩
noncomputable def c4851M : Machine 4 := unpackMachine4 18008671217
noncomputable def c4851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f0d3fc37cf0dc3c34cf0d0fc34f0f1fc3c400f1000c3c030c03c40f0d
noncomputable def c4851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ff30fffcf3bf0033c0fc33ceccf38c3f200fcb03f2f0fc8f3ce
noncomputable def c4851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261901) c4851tl c4851tr
noncomputable def c4851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4851t⟩
theorem c4851tl_closed : every (GhostNGram.checkLocal c4851M c4851S 2) c4851tl.values = true := by
  decide +kernel
theorem c4851tr_closed : every (GhostNGram.checkLocal c4851M c4851S 2) c4851tr.values = true := by
  decide +kernel
theorem c4851t_closed : every (GhostNGram.checkLocal c4851M c4851S 2) c4851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261901) c4851tl c4851tr (by decide +kernel) c4851tl_closed c4851tr_closed
noncomputable def c4851 : VerifiedNonhalting4 := ⟨c4851M,
  GhostNGram.check_neverHalts c4851M c4851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4851t_closed)⟩
noncomputable def c4852M : Machine 4 := unpackMachine4 18008703217
noncomputable def c4852tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b617adeba0ed80077ae83b61a7deba0ed83efa7e000000000601ab400001803b603be9f80ed856fa7e0
noncomputable def c4852tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1db7d3ef04ed58003ba1000e3beb0d40003efa91d0001ac48a040005f5228100017d6247400056fa91d
noncomputable def c4852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4852tll c4852tlr
noncomputable def c4852trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf7adf4d80768077d2e000fa7df4d8000624538201dafbd6f04076d6f5bc100000194e080006a45382
noncomputable def c4852trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1db5bea12c0768efa84b01dafbea12c003df5269701da000163c0038003697000fac49a5c076df5884b
noncomputable def c4852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019383645187) c4852trl c4852trr
noncomputable def c4852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31825288129) c4852tl c4852tr
noncomputable def c4852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x15be9f7d0efabeb17adf4fb8077adeafbd477adf52d6257d3c0018000), (unpackWindows 4 3 5 0x1da76ac0038000), c4852t⟩
theorem c4852tll_closed : every (GhostNGram.checkLocal c4852M c4852S 2) c4852tll.values = true := by
  decide +kernel
theorem c4852tlr_closed : every (GhostNGram.checkLocal c4852M c4852S 2) c4852tlr.values = true := by
  decide +kernel
theorem c4852tl_closed : every (GhostNGram.checkLocal c4852M c4852S 2) c4852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4852tll c4852tlr (by decide +kernel) c4852tll_closed c4852tlr_closed
theorem c4852trl_closed : every (GhostNGram.checkLocal c4852M c4852S 2) c4852trl.values = true := by
  decide +kernel
theorem c4852trr_closed : every (GhostNGram.checkLocal c4852M c4852S 2) c4852trr.values = true := by
  decide +kernel
theorem c4852tr_closed : every (GhostNGram.checkLocal c4852M c4852S 2) c4852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019383645187) c4852trl c4852trr (by decide +kernel) c4852trl_closed c4852trr_closed
theorem c4852t_closed : every (GhostNGram.checkLocal c4852M c4852S 2) c4852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31825288129) c4852tl c4852tr (by decide +kernel) c4852tl_closed c4852tr_closed
noncomputable def c4852 : VerifiedNonhalting4 := ⟨c4852M,
  GhostNGram.check_neverHalts c4852M c4852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4852t_closed)⟩
noncomputable def c4853M : Machine 4 := unpackMachine4 18008751217
noncomputable def c4853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f20cfc83f3d3fcf7ff3d3c3c7f0f1000c3c030003c40f3d
noncomputable def c4853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff03f0c3fcf0fffcf3bf003fcfc833ce3cf38f03f
noncomputable def c4853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c4853tl c4853tr
noncomputable def c4853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4853t⟩
theorem c4853tl_closed : every (GhostNGram.checkLocal c4853M c4853S 2) c4853tl.values = true := by
  decide +kernel
theorem c4853tr_closed : every (GhostNGram.checkLocal c4853M c4853S 2) c4853tr.values = true := by
  decide +kernel
theorem c4853t_closed : every (GhostNGram.checkLocal c4853M c4853S 2) c4853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c4853tl c4853tr (by decide +kernel) c4853tl_closed c4853tr_closed
noncomputable def c4853 : VerifiedNonhalting4 := ⟨c4853M,
  GhostNGram.check_neverHalts c4853M c4853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4853t_closed)⟩
noncomputable def c4854M : Machine 4 := unpackMachine4 18021447337
noncomputable def c4854tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x79d9b0b740000000ca066b736166e83cfb0b361926b70e166e801e601c2dd00038e16d4c000ed85b5300005b54180000000006026b4000018000010b6a870f3e8003864
noncomputable def c4854tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfaa0e65cf35c2da75301e6000163c079db5458f000e000e65c0798079eae01e766e7ab800000653823cd6000f284f35c2cdcb900014194e08f358000403
noncomputable def c4854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 111686273) c4854tl c4854tr
noncomputable def c4854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x216d36161c2d6d52cd80070859baa0c0018000), (unpackWindows 4 3 5 0x1e679ac0038000), c4854t⟩
theorem c4854tl_closed : every (GhostNGram.checkLocal c4854M c4854S 2) c4854tl.values = true := by
  decide +kernel
theorem c4854tr_closed : every (GhostNGram.checkLocal c4854M c4854S 2) c4854tr.values = true := by
  decide +kernel
theorem c4854t_closed : every (GhostNGram.checkLocal c4854M c4854S 2) c4854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 111686273) c4854tl c4854tr (by decide +kernel) c4854tl_closed c4854tr_closed
noncomputable def c4854 : VerifiedNonhalting4 := ⟨c4854M,
  GhostNGram.check_neverHalts c4854M c4854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4854t_closed)⟩
noncomputable def c4855M : Machine 4 := unpackMachine4 18021447537
noncomputable def c4855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4ffcfff00f133f3cfc00c30300fc03fc
noncomputable def c4855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc030fc83fe3ffbc3f
noncomputable def c4855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4855tl c4855tr
noncomputable def c4855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4855t⟩
theorem c4855tl_closed : every (GhostNGram.checkLocal c4855M c4855S 1) c4855tl.values = true := by
  decide +kernel
theorem c4855tr_closed : every (GhostNGram.checkLocal c4855M c4855S 1) c4855tr.values = true := by
  decide +kernel
theorem c4855t_closed : every (GhostNGram.checkLocal c4855M c4855S 1) c4855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4855tl c4855tr (by decide +kernel) c4855tl_closed c4855tr_closed
noncomputable def c4855 : VerifiedNonhalting4 := ⟨c4855M,
  GhostNGram.check_neverHalts c4855M c4855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4855t_closed)⟩
noncomputable def c4856M : Machine 4 := unpackMachine4 18024663217
noncomputable def c4856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c034ccdf3370f133c403100c303003c7cf1
noncomputable def c4856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff00cc3ff0ff3fe3ffbff2cfc8ff20ffbffe
noncomputable def c4856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4856tl c4856tr
noncomputable def c4856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4856t⟩
theorem c4856tl_closed : every (GhostNGram.checkLocal c4856M c4856S 1) c4856tl.values = true := by
  decide +kernel
theorem c4856tr_closed : every (GhostNGram.checkLocal c4856M c4856S 1) c4856tr.values = true := by
  decide +kernel
theorem c4856t_closed : every (GhostNGram.checkLocal c4856M c4856S 1) c4856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4856tl c4856tr (by decide +kernel) c4856tl_closed c4856tr_closed
noncomputable def c4856 : VerifiedNonhalting4 := ⟨c4856M,
  GhostNGram.check_neverHalts c4856M c4856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4856t_closed)⟩
noncomputable def c4857M : Machine 4 := unpackMachine4 18024671217
noncomputable def c4857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfcbccd3034ccdc0cb0f133c4c3100c303003c7cf1
noncomputable def c4857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc03fff8c03f0fc3fecff80feffcb03ec3f8ffe
noncomputable def c4857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4857tl c4857tr
noncomputable def c4857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4857t⟩
theorem c4857tl_closed : every (GhostNGram.checkLocal c4857M c4857S 1) c4857tl.values = true := by
  decide +kernel
theorem c4857tr_closed : every (GhostNGram.checkLocal c4857M c4857S 1) c4857tr.values = true := by
  decide +kernel
theorem c4857t_closed : every (GhostNGram.checkLocal c4857M c4857S 1) c4857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4857tl c4857tr (by decide +kernel) c4857tl_closed c4857tr_closed
noncomputable def c4857 : VerifiedNonhalting4 := ⟨c4857M,
  GhostNGram.check_neverHalts c4857M c4857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4857t_closed)⟩
noncomputable def c4858M : Machine 4 := unpackMachine4 18024679217
noncomputable def c4858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8ccdf3343f2c3c4cf100c303003c7cf1
noncomputable def c4858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ff03ff0fccfffff8c030ffb3fe3ffbc03
noncomputable def c4858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4858tl c4858tr
noncomputable def c4858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4858t⟩
theorem c4858tl_closed : every (GhostNGram.checkLocal c4858M c4858S 1) c4858tl.values = true := by
  decide +kernel
theorem c4858tr_closed : every (GhostNGram.checkLocal c4858M c4858S 1) c4858tr.values = true := by
  decide +kernel
theorem c4858t_closed : every (GhostNGram.checkLocal c4858M c4858S 1) c4858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4858tl c4858tr (by decide +kernel) c4858tl_closed c4858tr_closed
noncomputable def c4858 : VerifiedNonhalting4 := ⟨c4858M,
  GhostNGram.check_neverHalts c4858M c4858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4858t_closed)⟩
noncomputable def c4859M : Machine 4 := unpackMachine4 18024703217
noncomputable def c4859tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32d42813be4365a3a0ef945968e80000000ca04ef9322c8d800000000601eb400001803be401b2360ef95a2c8d8
noncomputable def c4859tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7e8d9166501df1647324077b2d1cc93bfa000d9940038d96d3d0001165a87400032daa1d3bd6000f2840778d91cc9
noncomputable def c4859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95765121) c4859tll c4859tlr
noncomputable def c4859trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b239ebe00016a14e080006a8538201de01e7ab8003da2cb7501facb45994077806cb75000ec8b2dd40000065382
noncomputable def c4859trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1decb6a54c0778d9695301df165a54c003b2d47973bd6000100c077800058f000e000de5c003db54797
noncomputable def c4859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1034133182) c4859trl c4859trr
noncomputable def c4859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34030032485) c4859tl c4859tr
noncomputable def c4859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x32da8b2c365adaa32d465a316446c8da2c645801b00018000), (unpackWindows 4 3 5 0x1de77ac0038000), c4859t⟩
theorem c4859tll_closed : every (GhostNGram.checkLocal c4859M c4859S 2) c4859tll.values = true := by
  decide +kernel
theorem c4859tlr_closed : every (GhostNGram.checkLocal c4859M c4859S 2) c4859tlr.values = true := by
  decide +kernel
theorem c4859tl_closed : every (GhostNGram.checkLocal c4859M c4859S 2) c4859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95765121) c4859tll c4859tlr (by decide +kernel) c4859tll_closed c4859tlr_closed
theorem c4859trl_closed : every (GhostNGram.checkLocal c4859M c4859S 2) c4859trl.values = true := by
  decide +kernel
theorem c4859trr_closed : every (GhostNGram.checkLocal c4859M c4859S 2) c4859trr.values = true := by
  decide +kernel
theorem c4859tr_closed : every (GhostNGram.checkLocal c4859M c4859S 2) c4859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1034133182) c4859trl c4859trr (by decide +kernel) c4859trl_closed c4859trr_closed
theorem c4859t_closed : every (GhostNGram.checkLocal c4859M c4859S 2) c4859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34030032485) c4859tl c4859tr (by decide +kernel) c4859tl_closed c4859tr_closed
noncomputable def c4859 : VerifiedNonhalting4 := ⟨c4859M,
  GhostNGram.check_neverHalts c4859M c4859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4859t_closed)⟩
noncomputable def c4860M : Machine 4 := unpackMachine4 18024711217
noncomputable def c4860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8ccdf334cf100c303003c7cf1
noncomputable def c4860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc03f0fcffe3cfbf3e0ffbffe
noncomputable def c4860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c4860tl c4860tr
noncomputable def c4860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4860t⟩
theorem c4860tl_closed : every (GhostNGram.checkLocal c4860M c4860S 1) c4860tl.values = true := by
  decide +kernel
theorem c4860tr_closed : every (GhostNGram.checkLocal c4860M c4860S 1) c4860tr.values = true := by
  decide +kernel
theorem c4860t_closed : every (GhostNGram.checkLocal c4860M c4860S 1) c4860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c4860tl c4860tr (by decide +kernel) c4860tl_closed c4860tr_closed
noncomputable def c4860 : VerifiedNonhalting4 := ⟨c4860M,
  GhostNGram.check_neverHalts c4860M c4860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4860t_closed)⟩
noncomputable def c4861M : Machine 4 := unpackMachine4 18024743217
noncomputable def c4861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3c7c3d33f40f100c3030f0c4cf1
noncomputable def c4861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc03f0fcffe33fbcfe0ffbffe
noncomputable def c4861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4861tl c4861tr
noncomputable def c4861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4861t⟩
theorem c4861tl_closed : every (GhostNGram.checkLocal c4861M c4861S 1) c4861tl.values = true := by
  decide +kernel
theorem c4861tr_closed : every (GhostNGram.checkLocal c4861M c4861S 1) c4861tr.values = true := by
  decide +kernel
theorem c4861t_closed : every (GhostNGram.checkLocal c4861M c4861S 1) c4861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4861tl c4861tr (by decide +kernel) c4861tl_closed c4861tr_closed
noncomputable def c4861 : VerifiedNonhalting4 := ⟨c4861M,
  GhostNGram.check_neverHalts c4861M c4861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4861t_closed)⟩
noncomputable def c4862M : Machine 4 := unpackMachine4 18024751217
noncomputable def c4862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3d33f7cfd03c4cf100c3030f0c7cf1
noncomputable def c4862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfffffbc03f0fc3fef0f8cfef3f8ffe
noncomputable def c4862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4862tl c4862tr
noncomputable def c4862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4862t⟩
theorem c4862tl_closed : every (GhostNGram.checkLocal c4862M c4862S 1) c4862tl.values = true := by
  decide +kernel
theorem c4862tr_closed : every (GhostNGram.checkLocal c4862M c4862S 1) c4862tr.values = true := by
  decide +kernel
theorem c4862t_closed : every (GhostNGram.checkLocal c4862M c4862S 1) c4862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4862tl c4862tr (by decide +kernel) c4862tl_closed c4862tr_closed
noncomputable def c4862 : VerifiedNonhalting4 := ⟨c4862M,
  GhostNGram.check_neverHalts c4862M c4862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4862t_closed)⟩
noncomputable def c4863M : Machine 4 := unpackMachine4 18024759217
noncomputable def c4863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfffff83fe3ffbc03f3f7cf133f40f100c303033c43f2
noncomputable def c4863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4863t⟩
theorem c4863t_closed : every (GhostNGram.checkLocal c4863M c4863S 1) c4863t.values = true := by
  decide +kernel
noncomputable def c4863 : VerifiedNonhalting4 := ⟨c4863M,
  GhostNGram.check_neverHalts c4863M c4863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4863t_closed)⟩
noncomputable def c4864M : Machine 4 := unpackMachine4 18024783217
noncomputable def c4864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd33c7cf100c303003c43f1
noncomputable def c4864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc030fc83fe3ffbc3f
noncomputable def c4864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4864tl c4864tr
noncomputable def c4864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4864t⟩
theorem c4864tl_closed : every (GhostNGram.checkLocal c4864M c4864S 1) c4864tl.values = true := by
  decide +kernel
theorem c4864tr_closed : every (GhostNGram.checkLocal c4864M c4864S 1) c4864tr.values = true := by
  decide +kernel
theorem c4864t_closed : every (GhostNGram.checkLocal c4864M c4864S 1) c4864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4864tl c4864tr (by decide +kernel) c4864tl_closed c4864tr_closed
noncomputable def c4864 : VerifiedNonhalting4 := ⟨c4864M,
  GhostNGram.check_neverHalts c4864M c4864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4864t_closed)⟩
noncomputable def c4865M : Machine 4 := unpackMachine4 18024791217
noncomputable def c4865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfffff83fe3ffbc03f3f7cf133f40f100c303033c43f2
noncomputable def c4865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4865t⟩
theorem c4865t_closed : every (GhostNGram.checkLocal c4865M c4865S 1) c4865t.values = true := by
  decide +kernel
noncomputable def c4865 : VerifiedNonhalting4 := ⟨c4865M,
  GhostNGram.check_neverHalts c4865M c4865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4865t_closed)⟩
noncomputable def c4866M : Machine 4 := unpackMachine4 18024799217
noncomputable def c4866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe33f7cfd0fc8cf100c303003c7cf1
noncomputable def c4866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffffbc03f0ffcff
noncomputable def c4866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c4866tl c4866tr
noncomputable def c4866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4866t⟩
theorem c4866tl_closed : every (GhostNGram.checkLocal c4866M c4866S 1) c4866tl.values = true := by
  decide +kernel
theorem c4866tr_closed : every (GhostNGram.checkLocal c4866M c4866S 1) c4866tr.values = true := by
  decide +kernel
theorem c4866t_closed : every (GhostNGram.checkLocal c4866M c4866S 1) c4866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c4866tl c4866tr (by decide +kernel) c4866tl_closed c4866tr_closed
noncomputable def c4866 : VerifiedNonhalting4 := ⟨c4866M,
  GhostNGram.check_neverHalts c4866M c4866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4866t_closed)⟩
noncomputable def c4867M : Machine 4 := unpackMachine4 18027847217
noncomputable def c4867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc03f0fcffef3f83fefffbc3ef0c83f233c4030c0c00f1f3c4cfe
noncomputable def c4867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4867t⟩
theorem c4867t_closed : every (GhostNGram.checkLocal c4867M c4867S 1) c4867t.values = true := by
  decide +kernel
noncomputable def c4867 : VerifiedNonhalting4 := ⟨c4867M,
  GhostNGram.check_neverHalts c4867M c4867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4867t_closed)⟩
noncomputable def c4868M : Machine 4 := unpackMachine4 18031047217
noncomputable def c4868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc033ffbffef0ffcf10fc80f100c303033c43fe
noncomputable def c4868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4868t⟩
theorem c4868t_closed : every (GhostNGram.checkLocal c4868M c4868S 1) c4868t.values = true := by
  decide +kernel
noncomputable def c4868 : VerifiedNonhalting4 := ⟨c4868M,
  GhostNGram.check_neverHalts c4868M c4868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4868t_closed)⟩
noncomputable def c4869M : Machine 4 := unpackMachine4 18037447237
noncomputable def c4869tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff303fcccff30cfcc03f330fccf3f30c3cc00f3303cc003300030f00c0000cc0333c3cc
noncomputable def c4869tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3fcf03f0c3fff3feccff8f3fefc00fc3f2c0fc8c3f2fc3c400f1c03c4f0f100fc833fe
noncomputable def c4869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c4869tl c4869tr
noncomputable def c4869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4869t⟩
theorem c4869tl_closed : every (GhostNGram.checkLocal c4869M c4869S 2) c4869tl.values = true := by
  decide +kernel
theorem c4869tr_closed : every (GhostNGram.checkLocal c4869M c4869S 2) c4869tr.values = true := by
  decide +kernel
theorem c4869t_closed : every (GhostNGram.checkLocal c4869M c4869S 2) c4869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c4869tl c4869tr (by decide +kernel) c4869tl_closed c4869tr_closed
noncomputable def c4869 : VerifiedNonhalting4 := ⟨c4869M,
  GhostNGram.check_neverHalts c4869M c4869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4869t_closed)⟩
noncomputable def c4870M : Machine 4 := unpackMachine4 18037447297
noncomputable def c4870tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f23c3c7f0f1003c4ffccfff3300f10ff30cfccf3f300fcc000c3c030c3f333fcc
noncomputable def c4870tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fffc3ff00ffc30ffcc3ff03fffc00cf3fefcff833fe30fcbc3f2ccff8f03f
noncomputable def c4870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c4870tl c4870tr
noncomputable def c4870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4870t⟩
theorem c4870tl_closed : every (GhostNGram.checkLocal c4870M c4870S 2) c4870tl.values = true := by
  decide +kernel
theorem c4870tr_closed : every (GhostNGram.checkLocal c4870M c4870S 2) c4870tr.values = true := by
  decide +kernel
theorem c4870t_closed : every (GhostNGram.checkLocal c4870M c4870S 2) c4870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c4870tl c4870tr (by decide +kernel) c4870tl_closed c4870tr_closed
noncomputable def c4870 : VerifiedNonhalting4 := ⟨c4870M,
  GhostNGram.check_neverHalts c4870M c4870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4870t_closed)⟩
noncomputable def c4871M : Machine 4 := unpackMachine4 18037447337
noncomputable def c4871tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a432813c56000ea862b70eb96d88adcdae5b60000000328100015cda4700038eb9b44000000006022b4000018000019b48600003b6b9b44
noncomputable def c4871tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c575cd9d2c078e6d258f000e000e25c003da4389701e396d72b8f15800040300000194e08000486538201e201d72b8078800058f
noncomputable def c4871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036654926521) c4871tl c4871tr
noncomputable def c4871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b5c8eb9ae6d96d403ae6d2ae5b690c0018000), (unpackWindows 4 3 5 0x1e278ac0038000), c4871t⟩
theorem c4871tl_closed : every (GhostNGram.checkLocal c4871M c4871S 2) c4871tl.values = true := by
  decide +kernel
theorem c4871tr_closed : every (GhostNGram.checkLocal c4871M c4871S 2) c4871tr.values = true := by
  decide +kernel
theorem c4871t_closed : every (GhostNGram.checkLocal c4871M c4871S 2) c4871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036654926521) c4871tl c4871tr (by decide +kernel) c4871tl_closed c4871tr_closed
noncomputable def c4871 : VerifiedNonhalting4 := ⟨c4871M,
  GhostNGram.check_neverHalts c4871M c4871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4871t_closed)⟩
noncomputable def c4872M : Machine 4 := unpackMachine4 18037447377
noncomputable def c4872tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c4872tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f13f33fccf3303cccf300f1
noncomputable def c4872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c4872tll c4872tlr
noncomputable def c4872trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefff8f3efcf83fefcc83f2f0c83323cc833e
noncomputable def c4872trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff3f0ffc3fc0ccc3f30fc3f
noncomputable def c4872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c4872trl c4872trr
noncomputable def c4872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4872tl c4872tr
noncomputable def c4872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4872t⟩
theorem c4872tll_closed : every (GhostNGram.checkLocal c4872M c4872S 1) c4872tll.values = true := by
  decide +kernel
theorem c4872tlr_closed : every (GhostNGram.checkLocal c4872M c4872S 1) c4872tlr.values = true := by
  decide +kernel
theorem c4872tl_closed : every (GhostNGram.checkLocal c4872M c4872S 1) c4872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c4872tll c4872tlr (by decide +kernel) c4872tll_closed c4872tlr_closed
theorem c4872trl_closed : every (GhostNGram.checkLocal c4872M c4872S 1) c4872trl.values = true := by
  decide +kernel
theorem c4872trr_closed : every (GhostNGram.checkLocal c4872M c4872S 1) c4872trr.values = true := by
  decide +kernel
theorem c4872tr_closed : every (GhostNGram.checkLocal c4872M c4872S 1) c4872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c4872trl c4872trr (by decide +kernel) c4872trl_closed c4872trr_closed
theorem c4872t_closed : every (GhostNGram.checkLocal c4872M c4872S 1) c4872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4872tl c4872tr (by decide +kernel) c4872tl_closed c4872tr_closed
noncomputable def c4872 : VerifiedNonhalting4 := ⟨c4872M,
  GhostNGram.check_neverHalts c4872M c4872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4872t_closed)⟩
noncomputable def c4873M : Machine 4 := unpackMachine4 18037447397
noncomputable def c4873tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccfc300cc3330f000c303003c03f0
noncomputable def c4873tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20fc4ff1ffc4cf13f33fcc03c7cf1
noncomputable def c4873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c4873tll c4873tlr
noncomputable def c4873trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33c0ff03330fc033ffbffe300c303
noncomputable def c4873trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fff0fc3f0cfff3f
noncomputable def c4873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c4873trl c4873trr
noncomputable def c4873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c4873tl c4873tr
noncomputable def c4873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4873t⟩
theorem c4873tll_closed : every (GhostNGram.checkLocal c4873M c4873S 1) c4873tll.values = true := by
  decide +kernel
theorem c4873tlr_closed : every (GhostNGram.checkLocal c4873M c4873S 1) c4873tlr.values = true := by
  decide +kernel
theorem c4873tl_closed : every (GhostNGram.checkLocal c4873M c4873S 1) c4873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c4873tll c4873tlr (by decide +kernel) c4873tll_closed c4873tlr_closed
theorem c4873trl_closed : every (GhostNGram.checkLocal c4873M c4873S 1) c4873trl.values = true := by
  decide +kernel
theorem c4873trr_closed : every (GhostNGram.checkLocal c4873M c4873S 1) c4873trr.values = true := by
  decide +kernel
theorem c4873tr_closed : every (GhostNGram.checkLocal c4873M c4873S 1) c4873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c4873trl c4873trr (by decide +kernel) c4873trl_closed c4873trr_closed
theorem c4873t_closed : every (GhostNGram.checkLocal c4873M c4873S 1) c4873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c4873tl c4873tr (by decide +kernel) c4873tl_closed c4873tr_closed
noncomputable def c4873 : VerifiedNonhalting4 := ⟨c4873M,
  GhostNGram.check_neverHalts c4873M c4873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4873t_closed)⟩
noncomputable def c4874M : Machine 4 := unpackMachine4 18037447477
noncomputable def c4874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10fc80f133c7cf10ff0ffc00c30300fc3ffc
noncomputable def c4874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc03f3f83fe3ffbc3f
noncomputable def c4874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4874tl c4874tr
noncomputable def c4874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4874t⟩
theorem c4874tl_closed : every (GhostNGram.checkLocal c4874M c4874S 1) c4874tl.values = true := by
  decide +kernel
theorem c4874tr_closed : every (GhostNGram.checkLocal c4874M c4874S 1) c4874tr.values = true := by
  decide +kernel
theorem c4874t_closed : every (GhostNGram.checkLocal c4874M c4874S 1) c4874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4874tl c4874tr (by decide +kernel) c4874tl_closed c4874tr_closed
noncomputable def c4874 : VerifiedNonhalting4 := ⟨c4874M,
  GhostNGram.check_neverHalts c4874M c4874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4874t_closed)⟩
noncomputable def c4875M : Machine 4 := unpackMachine4 18037447497
noncomputable def c4875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f133c7cf10ff0ffc00c30300fc3ffc
noncomputable def c4875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc030ff8ffefffbc3f
noncomputable def c4875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4875tl c4875tr
noncomputable def c4875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4875t⟩
theorem c4875tl_closed : every (GhostNGram.checkLocal c4875M c4875S 1) c4875tl.values = true := by
  decide +kernel
theorem c4875tr_closed : every (GhostNGram.checkLocal c4875M c4875S 1) c4875tr.values = true := by
  decide +kernel
theorem c4875t_closed : every (GhostNGram.checkLocal c4875M c4875S 1) c4875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4875tl c4875tr (by decide +kernel) c4875tl_closed c4875tr_closed
noncomputable def c4875 : VerifiedNonhalting4 := ⟨c4875M,
  GhostNGram.check_neverHalts c4875M c4875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4875t_closed)⟩
noncomputable def c4876M : Machine 4 := unpackMachine4 18037447537
noncomputable def c4876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f133c7cf10ff0ffc00c30300fc3ffc
noncomputable def c4876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc030ff8ffefffbc3f
noncomputable def c4876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4876tl c4876tr
noncomputable def c4876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4876t⟩
theorem c4876tl_closed : every (GhostNGram.checkLocal c4876M c4876S 1) c4876tl.values = true := by
  decide +kernel
theorem c4876tr_closed : every (GhostNGram.checkLocal c4876M c4876S 1) c4876tr.values = true := by
  decide +kernel
theorem c4876t_closed : every (GhostNGram.checkLocal c4876M c4876S 1) c4876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4876tl c4876tr (by decide +kernel) c4876tl_closed c4876tr_closed
noncomputable def c4876 : VerifiedNonhalting4 := ⟨c4876M,
  GhostNGram.check_neverHalts c4876M c4876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4876t_closed)⟩
noncomputable def c4877M : Machine 4 := unpackMachine4 18037447577
noncomputable def c4877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f133c7cf10ff0ffc00c30300fc3ffc
noncomputable def c4877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc030ff8ffefffbc3f
noncomputable def c4877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4877tl c4877tr
noncomputable def c4877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4877t⟩
theorem c4877tl_closed : every (GhostNGram.checkLocal c4877M c4877S 1) c4877tl.values = true := by
  decide +kernel
theorem c4877tr_closed : every (GhostNGram.checkLocal c4877M c4877S 1) c4877tr.values = true := by
  decide +kernel
theorem c4877t_closed : every (GhostNGram.checkLocal c4877M c4877S 1) c4877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4877tl c4877tr (by decide +kernel) c4877tl_closed c4877tr_closed
noncomputable def c4877 : VerifiedNonhalting4 := ⟨c4877M,
  GhostNGram.check_neverHalts c4877M c4877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4877t_closed)⟩
noncomputable def c4878M : Machine 4 := unpackMachine4 18037447597
noncomputable def c4878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7ffc03c4cf103f03fc00c30300fc0ffc
noncomputable def c4878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff00c3c30ff8ffefffbc3f
noncomputable def c4878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4878tl c4878tr
noncomputable def c4878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4878t⟩
theorem c4878tl_closed : every (GhostNGram.checkLocal c4878M c4878S 1) c4878tl.values = true := by
  decide +kernel
theorem c4878tr_closed : every (GhostNGram.checkLocal c4878M c4878S 1) c4878tr.values = true := by
  decide +kernel
theorem c4878t_closed : every (GhostNGram.checkLocal c4878M c4878S 1) c4878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4878tl c4878tr (by decide +kernel) c4878tl_closed c4878tr_closed
noncomputable def c4878 : VerifiedNonhalting4 := ⟨c4878M,
  GhostNGram.check_neverHalts c4878M c4878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4878t_closed)⟩
noncomputable def c4879M : Machine 4 := unpackMachine4 18040663217
noncomputable def c4879tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c40f100c303000c70f1
noncomputable def c4879tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf340cd3fc7ff100370cd
noncomputable def c4879tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c4879tll c4879tlr
noncomputable def c4879trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffbff20ffb3f203cb0f20fc8ff2
noncomputable def c4879trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3ffffbc0330fccff
noncomputable def c4879tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c4879trl c4879trr
noncomputable def c4879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c4879tl c4879tr
noncomputable def c4879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4879t⟩
theorem c4879tll_closed : every (GhostNGram.checkLocal c4879M c4879S 1) c4879tll.values = true := by
  decide +kernel
theorem c4879tlr_closed : every (GhostNGram.checkLocal c4879M c4879S 1) c4879tlr.values = true := by
  decide +kernel
theorem c4879tl_closed : every (GhostNGram.checkLocal c4879M c4879S 1) c4879tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c4879tll c4879tlr (by decide +kernel) c4879tll_closed c4879tlr_closed
theorem c4879trl_closed : every (GhostNGram.checkLocal c4879M c4879S 1) c4879trl.values = true := by
  decide +kernel
theorem c4879trr_closed : every (GhostNGram.checkLocal c4879M c4879S 1) c4879trr.values = true := by
  decide +kernel
theorem c4879tr_closed : every (GhostNGram.checkLocal c4879M c4879S 1) c4879tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c4879trl c4879trr (by decide +kernel) c4879trl_closed c4879trr_closed
theorem c4879t_closed : every (GhostNGram.checkLocal c4879M c4879S 1) c4879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c4879tl c4879tr (by decide +kernel) c4879tl_closed c4879tr_closed
noncomputable def c4879 : VerifiedNonhalting4 := ⟨c4879M,
  GhostNGram.check_neverHalts c4879M c4879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4879t_closed)⟩
noncomputable def c4880M : Machine 4 := unpackMachine4 18040671217
noncomputable def c4880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff343f2ffc43cd3f37cf10fc40f100c303033c4ff1
noncomputable def c4880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffec3f83fecffbc03
noncomputable def c4880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c4880tl c4880tr
noncomputable def c4880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4880t⟩
theorem c4880tl_closed : every (GhostNGram.checkLocal c4880M c4880S 1) c4880tl.values = true := by
  decide +kernel
theorem c4880tr_closed : every (GhostNGram.checkLocal c4880M c4880S 1) c4880tr.values = true := by
  decide +kernel
theorem c4880t_closed : every (GhostNGram.checkLocal c4880M c4880S 1) c4880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c4880tl c4880tr (by decide +kernel) c4880tl_closed c4880tr_closed
noncomputable def c4880 : VerifiedNonhalting4 := ⟨c4880M,
  GhostNGram.check_neverHalts c4880M c4880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4880t_closed)⟩
noncomputable def c4881M : Machine 4 := unpackMachine4 18040679217
noncomputable def c4881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcbfcd0fcb3cdffc43cd3f373f1f3c43f1c3c4030c0c00f133c4ff1
noncomputable def c4881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3ff00cc3f3ffbff20ffb3fefff80ff
noncomputable def c4881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4881tl c4881tr
noncomputable def c4881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4881t⟩
theorem c4881tl_closed : every (GhostNGram.checkLocal c4881M c4881S 1) c4881tl.values = true := by
  decide +kernel
theorem c4881tr_closed : every (GhostNGram.checkLocal c4881M c4881S 1) c4881tr.values = true := by
  decide +kernel
theorem c4881t_closed : every (GhostNGram.checkLocal c4881M c4881S 1) c4881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4881tl c4881tr (by decide +kernel) c4881tl_closed c4881tr_closed
noncomputable def c4881 : VerifiedNonhalting4 := ⟨c4881M,
  GhostNGram.check_neverHalts c4881M c4881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4881t_closed)⟩
noncomputable def c4882M : Machine 4 := unpackMachine4 18040743217
noncomputable def c4882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffdf0f4cfdf3f4cf1f3c7c3100c303003c43f1
noncomputable def c4882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfe0fc8cfe0ffbc03
noncomputable def c4882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4882tl c4882tr
noncomputable def c4882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4882t⟩
theorem c4882tl_closed : every (GhostNGram.checkLocal c4882M c4882S 1) c4882tl.values = true := by
  decide +kernel
theorem c4882tr_closed : every (GhostNGram.checkLocal c4882M c4882S 1) c4882tr.values = true := by
  decide +kernel
theorem c4882t_closed : every (GhostNGram.checkLocal c4882M c4882S 1) c4882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4882tl c4882tr (by decide +kernel) c4882tl_closed c4882tr_closed
noncomputable def c4882 : VerifiedNonhalting4 := ⟨c4882M,
  GhostNGram.check_neverHalts c4882M c4882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4882t_closed)⟩
noncomputable def c4883M : Machine 4 := unpackMachine4 18040751217
noncomputable def c4883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83fd3ff7ffd33c7cf100c303003c43f1
noncomputable def c4883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc03f3f83fe3ffbc3f
noncomputable def c4883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4883tl c4883tr
noncomputable def c4883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4883t⟩
theorem c4883tl_closed : every (GhostNGram.checkLocal c4883M c4883S 1) c4883tl.values = true := by
  decide +kernel
theorem c4883tr_closed : every (GhostNGram.checkLocal c4883M c4883S 1) c4883tr.values = true := by
  decide +kernel
theorem c4883t_closed : every (GhostNGram.checkLocal c4883M c4883S 1) c4883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4883tl c4883tr (by decide +kernel) c4883tl_closed c4883tr_closed
noncomputable def c4883 : VerifiedNonhalting4 := ⟨c4883M,
  GhostNGram.check_neverHalts c4883M c4883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4883t_closed)⟩
noncomputable def c4884M : Machine 4 := unpackMachine4 18040759217
noncomputable def c4884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0fc43fd3ff4cf100c303003c7cf1
noncomputable def c4884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc030ff8ffefffbc3f
noncomputable def c4884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4884tl c4884tr
noncomputable def c4884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4884t⟩
theorem c4884tl_closed : every (GhostNGram.checkLocal c4884M c4884S 1) c4884tl.values = true := by
  decide +kernel
theorem c4884tr_closed : every (GhostNGram.checkLocal c4884M c4884S 1) c4884tr.values = true := by
  decide +kernel
theorem c4884t_closed : every (GhostNGram.checkLocal c4884M c4884S 1) c4884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4884tl c4884tr (by decide +kernel) c4884tl_closed c4884tr_closed
noncomputable def c4884 : VerifiedNonhalting4 := ⟨c4884M,
  GhostNGram.check_neverHalts c4884M c4884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4884t_closed)⟩
noncomputable def c4885M : Machine 4 := unpackMachine4 18040783217
noncomputable def c4885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0fc43fd3ff4cf100c303003c7cf1
noncomputable def c4885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc030ff8ffefffbc3f
noncomputable def c4885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4885tl c4885tr
noncomputable def c4885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4885t⟩
theorem c4885tl_closed : every (GhostNGram.checkLocal c4885M c4885S 1) c4885tl.values = true := by
  decide +kernel
theorem c4885tr_closed : every (GhostNGram.checkLocal c4885M c4885S 1) c4885tr.values = true := by
  decide +kernel
theorem c4885t_closed : every (GhostNGram.checkLocal c4885M c4885S 1) c4885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4885tl c4885tr (by decide +kernel) c4885tl_closed c4885tr_closed
noncomputable def c4885 : VerifiedNonhalting4 := ⟨c4885M,
  GhostNGram.check_neverHalts c4885M c4885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4885t_closed)⟩
noncomputable def c4886M : Machine 4 := unpackMachine4 18040791217
noncomputable def c4886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0fc43fd3ff4cf100c303003c7cf1
noncomputable def c4886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc030ff8ffefffbc3f
noncomputable def c4886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4886tl c4886tr
noncomputable def c4886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4886t⟩
theorem c4886tl_closed : every (GhostNGram.checkLocal c4886M c4886S 1) c4886tl.values = true := by
  decide +kernel
theorem c4886tr_closed : every (GhostNGram.checkLocal c4886M c4886S 1) c4886tr.values = true := by
  decide +kernel
theorem c4886t_closed : every (GhostNGram.checkLocal c4886M c4886S 1) c4886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4886tl c4886tr (by decide +kernel) c4886tl_closed c4886tr_closed
noncomputable def c4886 : VerifiedNonhalting4 := ⟨c4886M,
  GhostNGram.check_neverHalts c4886M c4886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4886t_closed)⟩
noncomputable def c4887M : Machine 4 := unpackMachine4 18040799217
noncomputable def c4887tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xed580004039b56000100c0768075caedbe63ae6ed400000653827cda01d72ba6d58003aa1000e3ae6ed4000000328100000000601ab400001803b56000ea862f98eb9bb5
noncomputable def c4887tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x45e01d679dfb780759e700223ae5f7e2fd8eb97dfdbf63ae5f7dfb7d737dcf8be6000db5c000573789f7cda000163c0038003697045f5cdf73f6f980036d7
noncomputable def c4887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809602959) c4887tl c4887tr
noncomputable def c4887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1d7201d40018000), (unpackWindows 13 3 5 0x6dfb8bf7b7ce2f980117ede08bdf3680ed9b5676ac0038000), c4887t⟩
theorem c4887tl_closed : every (GhostNGram.checkLocal c4887M c4887S 2) c4887tl.values = true := by
  decide +kernel
theorem c4887tr_closed : every (GhostNGram.checkLocal c4887M c4887S 2) c4887tr.values = true := by
  decide +kernel
theorem c4887t_closed : every (GhostNGram.checkLocal c4887M c4887S 2) c4887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809602959) c4887tl c4887tr (by decide +kernel) c4887tl_closed c4887tr_closed
noncomputable def c4887 : VerifiedNonhalting4 := ⟨c4887M,
  GhostNGram.check_neverHalts c4887M c4887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4887t_closed)⟩
noncomputable def c4888M : Machine 4 := unpackMachine4 18043847217
noncomputable def c4888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0ffffef00ccff0ffbcf10fc80f100c303033c4ffe
noncomputable def c4888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4888t⟩
theorem c4888t_closed : every (GhostNGram.checkLocal c4888M c4888S 1) c4888t.values = true := by
  decide +kernel
noncomputable def c4888 : VerifiedNonhalting4 := ⟨c4888M,
  GhostNGram.check_neverHalts c4888M c4888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4888t_closed)⟩
noncomputable def c4889M : Machine 4 := unpackMachine4 18047047217
noncomputable def c4889tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0033c0fc33fe3cffbf3fe3c3c7f0f1000c3c030003c403f2
noncomputable def c4889tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff0c3fcf0fffc3fff3ff
noncomputable def c4889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c4889tl c4889tr
noncomputable def c4889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4889t⟩
theorem c4889tl_closed : every (GhostNGram.checkLocal c4889M c4889S 2) c4889tl.values = true := by
  decide +kernel
theorem c4889tr_closed : every (GhostNGram.checkLocal c4889M c4889S 2) c4889tr.values = true := by
  decide +kernel
theorem c4889t_closed : every (GhostNGram.checkLocal c4889M c4889S 2) c4889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c4889tl c4889tr (by decide +kernel) c4889tl_closed c4889tr_closed
noncomputable def c4889 : VerifiedNonhalting4 := ⟨c4889M,
  GhostNGram.check_neverHalts c4889M c4889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4889t_closed)⟩
noncomputable def c4890M : Machine 4 := unpackMachine4 18050247217
noncomputable def c4890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fcbc03f0fccf200c303103c7cf2
noncomputable def c4890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4890t⟩
theorem c4890t_closed : every (GhostNGram.checkLocal c4890M c4890S 1) c4890t.values = true := by
  decide +kernel
noncomputable def c4890 : VerifiedNonhalting4 := ⟨c4890M,
  GhostNGram.check_neverHalts c4890M c4890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4890t_closed)⟩
noncomputable def c4891M : Machine 4 := unpackMachine4 18114247217
noncomputable def c4891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc03ffc8c03f0fc3f2cfcb0f100c00f1c0c8ff2
noncomputable def c4891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4891t⟩
theorem c4891t_closed : every (GhostNGram.checkLocal c4891M c4891S 1) c4891t.values = true := by
  decide +kernel
noncomputable def c4891 : VerifiedNonhalting4 := ⟨c4891M,
  GhostNGram.check_neverHalts c4891M c4891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4891t_closed)⟩
noncomputable def c4892M : Machine 4 := unpackMachine4 18325447237
noncomputable def c4892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c40f133c4f0cf03030cfc333f0c3c03f0ccc0030c0c033003c0c0c
noncomputable def c4892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fff0fc3f33fff03ff3bc030f38ff1ffc43f23f3bcc3
noncomputable def c4892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4892tl c4892tr
noncomputable def c4892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4892t⟩
theorem c4892tl_closed : every (GhostNGram.checkLocal c4892M c4892S 1) c4892tl.values = true := by
  decide +kernel
theorem c4892tr_closed : every (GhostNGram.checkLocal c4892M c4892S 1) c4892tr.values = true := by
  decide +kernel
theorem c4892t_closed : every (GhostNGram.checkLocal c4892M c4892S 1) c4892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4892tl c4892tr (by decide +kernel) c4892tl_closed c4892tr_closed
noncomputable def c4892 : VerifiedNonhalting4 := ⟨c4892M,
  GhostNGram.check_neverHalts c4892M c4892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4892t_closed)⟩
noncomputable def c4893M : Machine 4 := unpackMachine4 18335047237
noncomputable def c4893tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0c0fc33f030300f000c3030ccc30f0
noncomputable def c4893tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc43f13fc4cf13c33f0c03c7cf1
noncomputable def c4893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c4893tll c4893tlr
noncomputable def c4893trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3fc0ccc3f30fc030f38fceff38303
noncomputable def c4893trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c4893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c4893trl c4893trr
noncomputable def c4893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4893tl c4893tr
noncomputable def c4893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4893t⟩
theorem c4893tll_closed : every (GhostNGram.checkLocal c4893M c4893S 1) c4893tll.values = true := by
  decide +kernel
theorem c4893tlr_closed : every (GhostNGram.checkLocal c4893M c4893S 1) c4893tlr.values = true := by
  decide +kernel
theorem c4893tl_closed : every (GhostNGram.checkLocal c4893M c4893S 1) c4893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c4893tll c4893tlr (by decide +kernel) c4893tll_closed c4893tlr_closed
theorem c4893trl_closed : every (GhostNGram.checkLocal c4893M c4893S 1) c4893trl.values = true := by
  decide +kernel
theorem c4893trr_closed : every (GhostNGram.checkLocal c4893M c4893S 1) c4893trr.values = true := by
  decide +kernel
theorem c4893tr_closed : every (GhostNGram.checkLocal c4893M c4893S 1) c4893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c4893trl c4893trr (by decide +kernel) c4893trl_closed c4893trr_closed
theorem c4893t_closed : every (GhostNGram.checkLocal c4893M c4893S 1) c4893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4893tl c4893tr (by decide +kernel) c4893tl_closed c4893tr_closed
noncomputable def c4893 : VerifiedNonhalting4 := ⟨c4893M,
  GhostNGram.check_neverHalts c4893M c4893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4893t_closed)⟩
noncomputable def c4894M : Machine 4 := unpackMachine4 18357447237
noncomputable def c4894t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fc30ff0cff8f0f100fcbf00303f3000cc00f30000c000c3c0303c03000f1
noncomputable def c4894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4894t⟩
theorem c4894t_closed : every (GhostNGram.checkLocal c4894M c4894S 2) c4894t.values = true := by
  decide +kernel
noncomputable def c4894 : VerifiedNonhalting4 := ⟨c4894M,
  GhostNGram.check_neverHalts c4894M c4894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4894t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
