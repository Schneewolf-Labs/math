import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c4604M : Machine 4 := unpackMachine4 17384703217
noncomputable def c4604tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe055b8d4076a9faa450000ab72874edc80005150001aa72874003bf54e3500014e50a04ed480002810000000ca05b19e9fa7d000000000601b19a9fa7d06c660029f600005b94281
noncomputable def c4604tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b62fd527cced881569f3000f4e51a5c076aadc8d2000e000da5c003db9469701da0017298000728538201da0001238076800ab653b62053f534ed8bf4fd4d00000194e08076ea9c8d2
noncomputable def c4604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31920728645) c4604tl c4604tr
noncomputable def c4604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x2adcd539a7e94fd0156b7294e51faa3f4f029e00280018000), (unpackWindows 4 3 5 0x3b6203b40038000), c4604t⟩
theorem c4604tl_closed : every (GhostNGram.checkLocal c4604M c4604S 2) c4604tl.values = true := by
  decide +kernel
theorem c4604tr_closed : every (GhostNGram.checkLocal c4604M c4604S 2) c4604tr.values = true := by
  decide +kernel
theorem c4604t_closed : every (GhostNGram.checkLocal c4604M c4604S 2) c4604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31920728645) c4604tl c4604tr (by decide +kernel) c4604tl_closed c4604tr_closed
noncomputable def c4604 : VerifiedNonhalting4 := ⟨c4604M,
  GhostNGram.check_neverHalts c4604M c4604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4604t_closed)⟩
noncomputable def c4605M : Machine 4 := unpackMachine4 16680711217
noncomputable def c4605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3e33fbcfef0343f200c3c3103c4c3e
noncomputable def c4605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4605t⟩
theorem c4605t_closed : every (GhostNGram.checkLocal c4605M c4605S 1) c4605t.values = true := by
  decide +kernel
noncomputable def c4605 : VerifiedNonhalting4 := ⟨c4605M,
  GhostNGram.check_neverHalts c4605M c4605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4605t_closed)⟩
noncomputable def c4606M : Machine 4 := unpackMachine4 16744719217
noncomputable def c4606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbc323337ccd33c8cf1f3c7c3100c303003c7c0d
noncomputable def c4606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcfccfff0fc33f3cffffef00c3fe33fbcfe3ff8c3f
noncomputable def c4606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4606tl c4606tr
noncomputable def c4606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4606t⟩
theorem c4606tl_closed : every (GhostNGram.checkLocal c4606M c4606S 1) c4606tl.values = true := by
  decide +kernel
theorem c4606tr_closed : every (GhostNGram.checkLocal c4606M c4606S 1) c4606tr.values = true := by
  decide +kernel
theorem c4606t_closed : every (GhostNGram.checkLocal c4606M c4606S 1) c4606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4606tl c4606tr (by decide +kernel) c4606tl_closed c4606tr_closed
noncomputable def c4606 : VerifiedNonhalting4 := ⟨c4606M,
  GhostNGram.check_neverHalts c4606M c4606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4606t_closed)⟩
noncomputable def c4607M : Machine 4 := unpackMachine4 17384719217
noncomputable def c4607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbccdf0c8cf203c7c0d00c3c30f0c4ccd
noncomputable def c4607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc33f3cfff3ff0ccc3ff0f8cfef3fbc3f
noncomputable def c4607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4607tl c4607tr
noncomputable def c4607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4607t⟩
theorem c4607tl_closed : every (GhostNGram.checkLocal c4607M c4607S 1) c4607tl.values = true := by
  decide +kernel
theorem c4607tr_closed : every (GhostNGram.checkLocal c4607M c4607S 1) c4607tr.values = true := by
  decide +kernel
theorem c4607t_closed : every (GhostNGram.checkLocal c4607M c4607S 1) c4607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4607tl c4607tr (by decide +kernel) c4607tl_closed c4607tr_closed
noncomputable def c4607 : VerifiedNonhalting4 := ⟨c4607M,
  GhostNGram.check_neverHalts c4607M c4607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4607t_closed)⟩
noncomputable def c4608M : Machine 4 := unpackMachine4 16680735237
noncomputable def c4608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c4cf1f3c7c0c00c3030f0c3c31
noncomputable def c4608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ff8ffefff8cfef3f43f2f0fbcfe
noncomputable def c4608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4608tl c4608tr
noncomputable def c4608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4608t⟩
theorem c4608tl_closed : every (GhostNGram.checkLocal c4608M c4608S 1) c4608tl.values = true := by
  decide +kernel
theorem c4608tr_closed : every (GhostNGram.checkLocal c4608M c4608S 1) c4608tr.values = true := by
  decide +kernel
theorem c4608t_closed : every (GhostNGram.checkLocal c4608M c4608S 1) c4608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4608tl c4608tr (by decide +kernel) c4608tl_closed c4608tr_closed
noncomputable def c4608 : VerifiedNonhalting4 := ⟨c4608M,
  GhostNGram.check_neverHalts c4608M c4608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4608t_closed)⟩
noncomputable def c4609M : Machine 4 := unpackMachine4 16680735337
noncomputable def c4609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff33fbcfe0fc8cfdf3f7c3e03c7c0cf0c400c00c3c303033c3d
noncomputable def c4609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4609t⟩
theorem c4609t_closed : every (GhostNGram.checkLocal c4609M c4609S 1) c4609t.values = true := by
  decide +kernel
noncomputable def c4609 : VerifiedNonhalting4 := ⟨c4609M,
  GhostNGram.check_neverHalts c4609M c4609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4609t_closed)⟩
noncomputable def c4610M : Machine 4 := unpackMachine4 16680735357
noncomputable def c4610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f8cfff0fbcfd0fc8cfef0f40f130f7c0c00c3c30f0c4cfd
noncomputable def c4610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4610t⟩
theorem c4610t_closed : every (GhostNGram.checkLocal c4610M c4610S 1) c4610t.values = true := by
  decide +kernel
noncomputable def c4610 : VerifiedNonhalting4 := ⟨c4610M,
  GhostNGram.check_neverHalts c4610M c4610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4610t_closed)⟩
noncomputable def c4611M : Machine 4 := unpackMachine4 16680735377
noncomputable def c4611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f8cfff0f83f230f8cfe33f40f1f0f7c0c00c3c30f0c7cfd
noncomputable def c4611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4611t⟩
theorem c4611t_closed : every (GhostNGram.checkLocal c4611M c4611S 1) c4611t.values = true := by
  decide +kernel
noncomputable def c4611 : VerifiedNonhalting4 := ⟨c4611M,
  GhostNGram.check_neverHalts c4611M c4611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4611t_closed)⟩
noncomputable def c4612M : Machine 4 := unpackMachine4 16680735437
noncomputable def c4612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe33ffc3ef3f43f233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c4612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4612t⟩
theorem c4612t_closed : every (GhostNGram.checkLocal c4612M c4612S 1) c4612t.values = true := by
  decide +kernel
noncomputable def c4612 : VerifiedNonhalting4 := ⟨c4612M,
  GhostNGram.check_neverHalts c4612M c4612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4612t_closed)⟩
noncomputable def c4613M : Machine 4 := unpackMachine4 16680735457
noncomputable def c4613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe33ffc3ef3f43f233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c4613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4613t⟩
theorem c4613t_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613t.values = true := by
  decide +kernel
noncomputable def c4613 : VerifiedNonhalting4 := ⟨c4613M,
  GhostNGram.check_neverHalts c4613M c4613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4613t_closed)⟩
noncomputable def c4614M : Machine 4 := unpackMachine4 16680735537
noncomputable def c4614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c4614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffccfef3fbffefff43f2f0f4cfdf3f7c3e
noncomputable def c4614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4614tl c4614tr
noncomputable def c4614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4614t⟩
theorem c4614tl_closed : every (GhostNGram.checkLocal c4614M c4614S 1) c4614tl.values = true := by
  decide +kernel
theorem c4614tr_closed : every (GhostNGram.checkLocal c4614M c4614S 1) c4614tr.values = true := by
  decide +kernel
theorem c4614t_closed : every (GhostNGram.checkLocal c4614M c4614S 1) c4614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4614tl c4614tr (by decide +kernel) c4614tl_closed c4614tr_closed
noncomputable def c4614 : VerifiedNonhalting4 := ⟨c4614M,
  GhostNGram.check_neverHalts c4614M c4614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4614t_closed)⟩
noncomputable def c4615M : Machine 4 := unpackMachine4 16680735557
noncomputable def c4615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe33ffc3ef3f43f233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c4615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4615t⟩
theorem c4615t_closed : every (GhostNGram.checkLocal c4615M c4615S 1) c4615t.values = true := by
  decide +kernel
noncomputable def c4615 : VerifiedNonhalting4 := ⟨c4615M,
  GhostNGram.check_neverHalts c4615M c4615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4615t_closed)⟩
noncomputable def c4616M : Machine 4 := unpackMachine4 16680735577
noncomputable def c4616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe33ffc3ef3f43f233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c4616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4616t⟩
theorem c4616t_closed : every (GhostNGram.checkLocal c4616M c4616S 1) c4616t.values = true := by
  decide +kernel
noncomputable def c4616 : VerifiedNonhalting4 := ⟨c4616M,
  GhostNGram.check_neverHalts c4616M c4616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4616t_closed)⟩
noncomputable def c4617M : Machine 4 := unpackMachine4 16680735597
noncomputable def c4617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff33f83f2f0fbcfe33f40f1f0f7c3c00c3c30f0c7cfd
noncomputable def c4617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4617t⟩
theorem c4617t_closed : every (GhostNGram.checkLocal c4617M c4617S 1) c4617t.values = true := by
  decide +kernel
noncomputable def c4617 : VerifiedNonhalting4 := ⟨c4617M,
  GhostNGram.check_neverHalts c4617M c4617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4617t_closed)⟩
noncomputable def c4618M : Machine 4 := unpackMachine4 16680743217
noncomputable def c4618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0f8cfef3fbc3d00c3c3103c43f2
noncomputable def c4618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4618t⟩
theorem c4618t_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618t.values = true := by
  decide +kernel
noncomputable def c4618 : VerifiedNonhalting4 := ⟨c4618M,
  GhostNGram.check_neverHalts c4618M c4618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4618t_closed)⟩
noncomputable def c4619M : Machine 4 := unpackMachine4 16744751217
noncomputable def c4619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3c7c3d33f40f100c3030f0c4cf1
noncomputable def c4619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff3ffbffef00fcfe0fcbc3e33f83fe
noncomputable def c4619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4619tl c4619tr
noncomputable def c4619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4619t⟩
theorem c4619tl_closed : every (GhostNGram.checkLocal c4619M c4619S 1) c4619tl.values = true := by
  decide +kernel
theorem c4619tr_closed : every (GhostNGram.checkLocal c4619M c4619S 1) c4619tr.values = true := by
  decide +kernel
theorem c4619t_closed : every (GhostNGram.checkLocal c4619M c4619S 1) c4619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4619tl c4619tr (by decide +kernel) c4619tl_closed c4619tr_closed
noncomputable def c4619 : VerifiedNonhalting4 := ⟨c4619M,
  GhostNGram.check_neverHalts c4619M c4619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4619t_closed)⟩
noncomputable def c4620M : Machine 4 := unpackMachine4 17384751217
noncomputable def c4620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccff33f83f2f0fbcfef3f7c3d33f7c3100c3c3003c7c32
noncomputable def c4620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4620t⟩
theorem c4620t_closed : every (GhostNGram.checkLocal c4620M c4620S 1) c4620t.values = true := by
  decide +kernel
noncomputable def c4620 : VerifiedNonhalting4 := ⟨c4620M,
  GhostNGram.check_neverHalts c4620M c4620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4620t_closed)⟩
noncomputable def c4621M : Machine 4 := unpackMachine4 16744759217
noncomputable def c4621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3d33f7cfd03c4cf100c3030f0c7cf1
noncomputable def c4621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfffffbc03f0fc3fef0f8cfef3f8ffe
noncomputable def c4621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4621tl c4621tr
noncomputable def c4621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4621t⟩
theorem c4621tl_closed : every (GhostNGram.checkLocal c4621M c4621S 1) c4621tl.values = true := by
  decide +kernel
theorem c4621tr_closed : every (GhostNGram.checkLocal c4621M c4621S 1) c4621tr.values = true := by
  decide +kernel
theorem c4621t_closed : every (GhostNGram.checkLocal c4621M c4621S 1) c4621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4621tl c4621tr (by decide +kernel) c4621tl_closed c4621tr_closed
noncomputable def c4621 : VerifiedNonhalting4 := ⟨c4621M,
  GhostNGram.check_neverHalts c4621M c4621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4621t_closed)⟩
noncomputable def c4622M : Machine 4 := unpackMachine4 17384759217
noncomputable def c4622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3f33f83f2f0fbcfef3f7c3d33f7c3100c3c3003c7c32
noncomputable def c4622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4622t⟩
theorem c4622t_closed : every (GhostNGram.checkLocal c4622M c4622S 1) c4622t.values = true := by
  decide +kernel
noncomputable def c4622 : VerifiedNonhalting4 := ⟨c4622M,
  GhostNGram.check_neverHalts c4622M c4622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4622t_closed)⟩
noncomputable def c4623M : Machine 4 := unpackMachine4 16680775237
noncomputable def c4623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f1c3c7ccc00c300c3333c31
noncomputable def c4623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcfe33ffc3ecfc8ff2ffc8cfe
noncomputable def c4623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4623tl c4623tr
noncomputable def c4623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4623t⟩
theorem c4623tl_closed : every (GhostNGram.checkLocal c4623M c4623S 1) c4623tl.values = true := by
  decide +kernel
theorem c4623tr_closed : every (GhostNGram.checkLocal c4623M c4623S 1) c4623tr.values = true := by
  decide +kernel
theorem c4623t_closed : every (GhostNGram.checkLocal c4623M c4623S 1) c4623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4623tl c4623tr (by decide +kernel) c4623tl_closed c4623tr_closed
noncomputable def c4623 : VerifiedNonhalting4 := ⟨c4623M,
  GhostNGram.check_neverHalts c4623M c4623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4623t_closed)⟩
noncomputable def c4624M : Machine 4 := unpackMachine4 16680775257
noncomputable def c4624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d03c43f1ff303cc3f33c313330ff0ffc3cf000c0cf00fc3ccc
noncomputable def c4624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3fbc3e33fbffefff73fd3ff7cfd03f70fd0ff43f2
noncomputable def c4624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4624tl c4624tr
noncomputable def c4624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4624t⟩
theorem c4624tl_closed : every (GhostNGram.checkLocal c4624M c4624S 1) c4624tl.values = true := by
  decide +kernel
theorem c4624tr_closed : every (GhostNGram.checkLocal c4624M c4624S 1) c4624tr.values = true := by
  decide +kernel
theorem c4624t_closed : every (GhostNGram.checkLocal c4624M c4624S 1) c4624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4624tl c4624tr (by decide +kernel) c4624tl_closed c4624tr_closed
noncomputable def c4624 : VerifiedNonhalting4 := ⟨c4624M,
  GhostNGram.check_neverHalts c4624M c4624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4624t_closed)⟩
noncomputable def c4625M : Machine 4 := unpackMachine4 16680775277
noncomputable def c4625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f43f203c70f130f7ccc30c70cc00c00cc3333c31
noncomputable def c4625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff0fe33fbcfec0fbc3e3fcbff200f80fe
noncomputable def c4625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4625tl c4625tr
noncomputable def c4625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4625t⟩
theorem c4625tl_closed : every (GhostNGram.checkLocal c4625M c4625S 1) c4625tl.values = true := by
  decide +kernel
theorem c4625tr_closed : every (GhostNGram.checkLocal c4625M c4625S 1) c4625tr.values = true := by
  decide +kernel
theorem c4625t_closed : every (GhostNGram.checkLocal c4625M c4625S 1) c4625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4625tl c4625tr (by decide +kernel) c4625tl_closed c4625tr_closed
noncomputable def c4625 : VerifiedNonhalting4 := ⟨c4625M,
  GhostNGram.check_neverHalts c4625M c4625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4625t_closed)⟩
noncomputable def c4626M : Machine 4 := unpackMachine4 16680775337
noncomputable def c4626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc40f1ff33ccc3f33c31fc3030c3c30c0c00c000cf030ccc
noncomputable def c4626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ff8cfef3fbffef0fbffd0fcbf3dffc7c3df3f7f3e
noncomputable def c4626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c4626tl c4626tr
noncomputable def c4626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4626t⟩
theorem c4626tl_closed : every (GhostNGram.checkLocal c4626M c4626S 1) c4626tl.values = true := by
  decide +kernel
theorem c4626tr_closed : every (GhostNGram.checkLocal c4626M c4626S 1) c4626tr.values = true := by
  decide +kernel
theorem c4626t_closed : every (GhostNGram.checkLocal c4626M c4626S 1) c4626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c4626tl c4626tr (by decide +kernel) c4626tl_closed c4626tr_closed
noncomputable def c4626 : VerifiedNonhalting4 := ⟨c4626M,
  GhostNGram.check_neverHalts c4626M c4626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4626t_closed)⟩
noncomputable def c4627M : Machine 4 := unpackMachine4 16680775437
noncomputable def c4627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c4627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccfef3f83f2f0f4cfdf3f7c3e
noncomputable def c4627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4627tl c4627tr
noncomputable def c4627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4627t⟩
theorem c4627tl_closed : every (GhostNGram.checkLocal c4627M c4627S 1) c4627tl.values = true := by
  decide +kernel
theorem c4627tr_closed : every (GhostNGram.checkLocal c4627M c4627S 1) c4627tr.values = true := by
  decide +kernel
theorem c4627t_closed : every (GhostNGram.checkLocal c4627M c4627S 1) c4627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4627tl c4627tr (by decide +kernel) c4627tl_closed c4627tr_closed
noncomputable def c4627 : VerifiedNonhalting4 := ⟨c4627M,
  GhostNGram.check_neverHalts c4627M c4627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4627t_closed)⟩
noncomputable def c4628M : Machine 4 := unpackMachine4 16680775457
noncomputable def c4628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe33fc3f2f0f8cfef0c40f100c0cfcf3f3c3d
noncomputable def c4628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4628t⟩
theorem c4628t_closed : every (GhostNGram.checkLocal c4628M c4628S 1) c4628t.values = true := by
  decide +kernel
noncomputable def c4628 : VerifiedNonhalting4 := ⟨c4628M,
  GhostNGram.check_neverHalts c4628M c4628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4628t_closed)⟩
noncomputable def c4629M : Machine 4 := unpackMachine4 16680775477
noncomputable def c4629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe33fc3f2f0f8cfef0c40f100c0cfcf3f3c3d
noncomputable def c4629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4629t⟩
theorem c4629t_closed : every (GhostNGram.checkLocal c4629M c4629S 1) c4629t.values = true := by
  decide +kernel
noncomputable def c4629 : VerifiedNonhalting4 := ⟨c4629M,
  GhostNGram.check_neverHalts c4629M c4629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4629t_closed)⟩
noncomputable def c4630M : Machine 4 := unpackMachine4 16680775537
noncomputable def c4630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c4630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3fbffe33ffc3ef3f7ffd0fc8cfe
noncomputable def c4630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4630tl c4630tr
noncomputable def c4630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4630t⟩
theorem c4630tl_closed : every (GhostNGram.checkLocal c4630M c4630S 1) c4630tl.values = true := by
  decide +kernel
theorem c4630tr_closed : every (GhostNGram.checkLocal c4630M c4630S 1) c4630tr.values = true := by
  decide +kernel
theorem c4630t_closed : every (GhostNGram.checkLocal c4630M c4630S 1) c4630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4630tl c4630tr (by decide +kernel) c4630tl_closed c4630tr_closed
noncomputable def c4630 : VerifiedNonhalting4 := ⟨c4630M,
  GhostNGram.check_neverHalts c4630M c4630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4630t_closed)⟩
noncomputable def c4631M : Machine 4 := unpackMachine4 16680775557
noncomputable def c4631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0f7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c4631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffcfefff8cff0fcbc3e0ff4ffdfff4cfe
noncomputable def c4631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4631tl c4631tr
noncomputable def c4631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4631t⟩
theorem c4631tl_closed : every (GhostNGram.checkLocal c4631M c4631S 1) c4631tl.values = true := by
  decide +kernel
theorem c4631tr_closed : every (GhostNGram.checkLocal c4631M c4631S 1) c4631tr.values = true := by
  decide +kernel
theorem c4631t_closed : every (GhostNGram.checkLocal c4631M c4631S 1) c4631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4631tl c4631tr (by decide +kernel) c4631tl_closed c4631tr_closed
noncomputable def c4631 : VerifiedNonhalting4 := ⟨c4631M,
  GhostNGram.check_neverHalts c4631M c4631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4631t_closed)⟩
noncomputable def c4632M : Machine 4 := unpackMachine4 16680775577
noncomputable def c4632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7c3103c7c3d0ff0ffc00c0cfcf3f3ffc
noncomputable def c4632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcffefff8cff33fbcfefff43f2f0f83fe
noncomputable def c4632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4632tl c4632tr
noncomputable def c4632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4632t⟩
theorem c4632tl_closed : every (GhostNGram.checkLocal c4632M c4632S 1) c4632tl.values = true := by
  decide +kernel
theorem c4632tr_closed : every (GhostNGram.checkLocal c4632M c4632S 1) c4632tr.values = true := by
  decide +kernel
theorem c4632t_closed : every (GhostNGram.checkLocal c4632M c4632S 1) c4632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4632tl c4632tr (by decide +kernel) c4632tl_closed c4632tr_closed
noncomputable def c4632 : VerifiedNonhalting4 := ⟨c4632M,
  GhostNGram.check_neverHalts c4632M c4632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4632t_closed)⟩
noncomputable def c4633M : Machine 4 := unpackMachine4 16680775597
noncomputable def c4633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fccfef3f83ff0fc80f1f0f7cfc00c0cfcf0c7c3e
noncomputable def c4633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4633t⟩
theorem c4633t_closed : every (GhostNGram.checkLocal c4633M c4633S 1) c4633t.values = true := by
  decide +kernel
noncomputable def c4633 : VerifiedNonhalting4 := ⟨c4633M,
  GhostNGram.check_neverHalts c4633M c4633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4633t_closed)⟩
noncomputable def c4634M : Machine 4 := unpackMachine4 16680783217
noncomputable def c4634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f43f100c3c3103c7c3d
noncomputable def c4634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33fccfefff43f2f0fbcfe
noncomputable def c4634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4634tl c4634tr
noncomputable def c4634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4634t⟩
theorem c4634tl_closed : every (GhostNGram.checkLocal c4634M c4634S 1) c4634tl.values = true := by
  decide +kernel
theorem c4634tr_closed : every (GhostNGram.checkLocal c4634M c4634S 1) c4634tr.values = true := by
  decide +kernel
theorem c4634t_closed : every (GhostNGram.checkLocal c4634M c4634S 1) c4634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4634tl c4634tr (by decide +kernel) c4634tl_closed c4634tr_closed
noncomputable def c4634 : VerifiedNonhalting4 := ⟨c4634M,
  GhostNGram.check_neverHalts c4634M c4634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4634t_closed)⟩
noncomputable def c4635M : Machine 4 := unpackMachine4 16680791217
noncomputable def c4635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0f8cfef3fbc3d00c3c3103c43f2
noncomputable def c4635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4635t⟩
theorem c4635t_closed : every (GhostNGram.checkLocal c4635M c4635S 1) c4635t.values = true := by
  decide +kernel
noncomputable def c4635 : VerifiedNonhalting4 := ⟨c4635M,
  GhostNGram.check_neverHalts c4635M c4635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4635t_closed)⟩
noncomputable def c4636M : Machine 4 := unpackMachine4 16680799217
noncomputable def c4636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fccfef3f8cfff0f43f200c3c3103c7c3e
noncomputable def c4636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4636t⟩
theorem c4636t_closed : every (GhostNGram.checkLocal c4636M c4636S 1) c4636t.values = true := by
  decide +kernel
noncomputable def c4636 : VerifiedNonhalting4 := ⟨c4636M,
  GhostNGram.check_neverHalts c4636M c4636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4636t_closed)⟩
noncomputable def c4637M : Machine 4 := unpackMachine4 16747847217
noncomputable def c4637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfffffbc030ff8cfef3f8ffe0fcbcf1f0c80f100c303033c7c3e
noncomputable def c4637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4637t⟩
theorem c4637t_closed : every (GhostNGram.checkLocal c4637M c4637S 1) c4637t.values = true := by
  decide +kernel
noncomputable def c4637 : VerifiedNonhalting4 := ⟨c4637M,
  GhostNGram.check_neverHalts c4637M c4637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4637t_closed)⟩
noncomputable def c4638M : Machine 4 := unpackMachine4 16811847217
noncomputable def c4638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fc3f2f0fbc03f0c8cf200c303103c7cf2
noncomputable def c4638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4638t⟩
theorem c4638t_closed : every (GhostNGram.checkLocal c4638M c4638S 1) c4638t.values = true := by
  decide +kernel
noncomputable def c4638 : VerifiedNonhalting4 := ⟨c4638M,
  GhostNGram.check_neverHalts c4638M c4638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4638t_closed)⟩
noncomputable def c4639M : Machine 4 := unpackMachine4 17067847337
noncomputable def c4639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f2f0fbc03f0300f100c000c3033c32
noncomputable def c4639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4639t⟩
theorem c4639t_closed : every (GhostNGram.checkLocal c4639M c4639S 1) c4639t.values = true := by
  decide +kernel
noncomputable def c4639 : VerifiedNonhalting4 := ⟨c4639M,
  GhostNGram.check_neverHalts c4639M c4639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4639t_closed)⟩
noncomputable def c4640M : Machine 4 := unpackMachine4 17067847397
noncomputable def c4640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc03ff0fbc0330fcc32f0cbc0c00c0c0c03c43f2
noncomputable def c4640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4640t⟩
theorem c4640t_closed : every (GhostNGram.checkLocal c4640M c4640S 1) c4640t.values = true := by
  decide +kernel
noncomputable def c4640 : VerifiedNonhalting4 := ⟨c4640M,
  GhostNGram.check_neverHalts c4640M c4640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4640t_closed)⟩
noncomputable def c4641M : Machine 4 := unpackMachine4 17067847537
noncomputable def c4641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c4641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffffbc0333ffc3e0fc7c320fcbcfe
noncomputable def c4641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4641tl c4641tr
noncomputable def c4641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4641t⟩
theorem c4641tl_closed : every (GhostNGram.checkLocal c4641M c4641S 1) c4641tl.values = true := by
  decide +kernel
theorem c4641tr_closed : every (GhostNGram.checkLocal c4641M c4641S 1) c4641tr.values = true := by
  decide +kernel
theorem c4641t_closed : every (GhostNGram.checkLocal c4641M c4641S 1) c4641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4641tl c4641tr (by decide +kernel) c4641tl_closed c4641tr_closed
noncomputable def c4641 : VerifiedNonhalting4 := ⟨c4641M,
  GhostNGram.check_neverHalts c4641M c4641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4641t_closed)⟩
noncomputable def c4642M : Machine 4 := unpackMachine4 17067847597
noncomputable def c4642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc0303ffc320fcbc3c00c0c3c03c4c3e
noncomputable def c4642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4642t⟩
theorem c4642t_closed : every (GhostNGram.checkLocal c4642M c4642S 1) c4642t.values = true := by
  decide +kernel
noncomputable def c4642 : VerifiedNonhalting4 := ⟨c4642M,
  GhostNGram.check_neverHalts c4642M c4642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4642t_closed)⟩
noncomputable def c4643M : Machine 4 := unpackMachine4 17387863217
noncomputable def c4643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf337c3203c70f100c3c3000c700d
noncomputable def c4643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0ccc3f33ffff20fcb3f23fcbc3e
noncomputable def c4643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4643tl c4643tr
noncomputable def c4643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4643t⟩
theorem c4643tl_closed : every (GhostNGram.checkLocal c4643M c4643S 1) c4643tl.values = true := by
  decide +kernel
theorem c4643tr_closed : every (GhostNGram.checkLocal c4643M c4643S 1) c4643tr.values = true := by
  decide +kernel
theorem c4643t_closed : every (GhostNGram.checkLocal c4643M c4643S 1) c4643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4643tl c4643tr (by decide +kernel) c4643tl_closed c4643tr_closed
noncomputable def c4643 : VerifiedNonhalting4 := ⟨c4643M,
  GhostNGram.check_neverHalts c4643M c4643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4643t_closed)⟩
noncomputable def c4644M : Machine 4 := unpackMachine4 17387871217
noncomputable def c4644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbccd30cb0f100c3c3003c4ccd
noncomputable def c4644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ff03ecfc8ff2ffcbc3e
noncomputable def c4644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4644tl c4644tr
noncomputable def c4644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4644t⟩
theorem c4644tl_closed : every (GhostNGram.checkLocal c4644M c4644S 1) c4644tl.values = true := by
  decide +kernel
theorem c4644tr_closed : every (GhostNGram.checkLocal c4644M c4644S 1) c4644tr.values = true := by
  decide +kernel
theorem c4644t_closed : every (GhostNGram.checkLocal c4644M c4644S 1) c4644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4644tl c4644tr (by decide +kernel) c4644tl_closed c4644tr_closed
noncomputable def c4644 : VerifiedNonhalting4 := ⟨c4644M,
  GhostNGram.check_neverHalts c4644M c4644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4644t_closed)⟩
noncomputable def c4645M : Machine 4 := unpackMachine4 17387879217
noncomputable def c4645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbccd30cb0f100c3c3003c4ccd
noncomputable def c4645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff03f33ffc3ecfc8ff2ffcbc33
noncomputable def c4645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4645tl c4645tr
noncomputable def c4645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4645t⟩
theorem c4645tl_closed : every (GhostNGram.checkLocal c4645M c4645S 1) c4645tl.values = true := by
  decide +kernel
theorem c4645tr_closed : every (GhostNGram.checkLocal c4645M c4645S 1) c4645tr.values = true := by
  decide +kernel
theorem c4645t_closed : every (GhostNGram.checkLocal c4645M c4645S 1) c4645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4645tl c4645tr (by decide +kernel) c4645tl_closed c4645tr_closed
noncomputable def c4645 : VerifiedNonhalting4 := ⟨c4645M,
  GhostNGram.check_neverHalts c4645M c4645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4645t_closed)⟩
noncomputable def c4646M : Machine 4 := unpackMachine4 17387903217
noncomputable def c4646tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca05b198f147d86c66fc51f61b19d1f87d00000000060167480001806c6601e1f41b19e1f87d0
noncomputable def c4646tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf8a5b4d40768f14b2d000efc534d400052daa1d00016d50a04ed58078a1d00018a6a875ab38003c25
noncomputable def c4646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87376513) c4646tll c4646tlr
noncomputable def c4646trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1da000163800000653820001aa14e08ed8bf0fc4d01db87e2914ed8e28fc4d3b623c3f134ed58000382
noncomputable def c4646trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b638a5a7aced88f149eb3b62fc527ac003d35469701db4b6a349ab38000483000e000da5c003db54697
noncomputable def c4646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31912995026) c4646trl c4646trr
noncomputable def c4646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31895554629) c4646tl c4646tr
noncomputable def c4646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x14b6b14d61f8a3f001e314b5b54a6a8fc5078a3f0f1e1f8a3c0018000), (unpackWindows 6 3 5 0xed880ed3b56d59c0038000), c4646t⟩
theorem c4646tll_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646tll.values = true := by
  decide +kernel
theorem c4646tlr_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646tlr.values = true := by
  decide +kernel
theorem c4646tl_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87376513) c4646tll c4646tlr (by decide +kernel) c4646tll_closed c4646tlr_closed
theorem c4646trl_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646trl.values = true := by
  decide +kernel
theorem c4646trr_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646trr.values = true := by
  decide +kernel
theorem c4646tr_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31912995026) c4646trl c4646trr (by decide +kernel) c4646trl_closed c4646trr_closed
theorem c4646t_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31895554629) c4646tl c4646tr (by decide +kernel) c4646tl_closed c4646tr_closed
noncomputable def c4646 : VerifiedNonhalting4 := ⟨c4646M,
  GhostNGram.check_neverHalts c4646M c4646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4646t_closed)⟩
noncomputable def c4647M : Machine 4 := unpackMachine4 17387911217
noncomputable def c4647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc33f0fcf3ef0f833efcfbcf2f0c8cf23334030f0c00f1f3343f2
noncomputable def c4647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4647t⟩
theorem c4647t_closed : every (GhostNGram.checkLocal c4647M c4647S 1) c4647t.values = true := by
  decide +kernel
noncomputable def c4647 : VerifiedNonhalting4 := ⟨c4647M,
  GhostNGram.check_neverHalts c4647M c4647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4647t_closed)⟩
noncomputable def c4648M : Machine 4 := unpackMachine4 17387919217
noncomputable def c4648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcf3ffcffc3ff0fbc330cffcf2f0c8cf23334030f0c00f1f3343f2
noncomputable def c4648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4648t⟩
theorem c4648t_closed : every (GhostNGram.checkLocal c4648M c4648S 1) c4648t.values = true := by
  decide +kernel
noncomputable def c4648 : VerifiedNonhalting4 := ⟨c4648M,
  GhostNGram.check_neverHalts c4648M c4648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4648t_closed)⟩
noncomputable def c4649M : Machine 4 := unpackMachine4 17387943217
noncomputable def c4649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccff33f83f2f0fbcfef3f7c3d33f7c3100c3c3003c7c32
noncomputable def c4649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4649t⟩
theorem c4649t_closed : every (GhostNGram.checkLocal c4649M c4649S 1) c4649t.values = true := by
  decide +kernel
noncomputable def c4649 : VerifiedNonhalting4 := ⟨c4649M,
  GhostNGram.check_neverHalts c4649M c4649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4649t_closed)⟩
noncomputable def c4650M : Machine 4 := unpackMachine4 17387951217
noncomputable def c4650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f2f0fbc3333f7cfd00c3c3003c7c32
noncomputable def c4650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4650t⟩
theorem c4650t_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650t.values = true := by
  decide +kernel
noncomputable def c4650 : VerifiedNonhalting4 := ⟨c4650M,
  GhostNGram.check_neverHalts c4650M c4650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4650t_closed)⟩
noncomputable def c4651M : Machine 4 := unpackMachine4 17387959217
noncomputable def c4651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fc3f2f0fbc3333f7cfd00c3c3003c7c32
noncomputable def c4651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4651t⟩
theorem c4651t_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651t.values = true := by
  decide +kernel
noncomputable def c4651 : VerifiedNonhalting4 := ⟨c4651M,
  GhostNGram.check_neverHalts c4651M c4651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4651t_closed)⟩
noncomputable def c4652M : Machine 4 := unpackMachine4 17387983217
noncomputable def c4652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff43f100c3c3003c4cfd
noncomputable def c4652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333ffcfef0c83f2f0fbffe
noncomputable def c4652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4652tl c4652tr
noncomputable def c4652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4652t⟩
theorem c4652tl_closed : every (GhostNGram.checkLocal c4652M c4652S 1) c4652tl.values = true := by
  decide +kernel
theorem c4652tr_closed : every (GhostNGram.checkLocal c4652M c4652S 1) c4652tr.values = true := by
  decide +kernel
theorem c4652t_closed : every (GhostNGram.checkLocal c4652M c4652S 1) c4652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4652tl c4652tr (by decide +kernel) c4652tl_closed c4652tr_closed
noncomputable def c4652 : VerifiedNonhalting4 := ⟨c4652M,
  GhostNGram.check_neverHalts c4652M c4652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4652t_closed)⟩
noncomputable def c4653M : Machine 4 := unpackMachine4 17387991217
noncomputable def c4653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfffffbc330ff8cfef3f8ffe0fcbcfdf0c80f100c3c3033f7c3e
noncomputable def c4653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4653t⟩
theorem c4653t_closed : every (GhostNGram.checkLocal c4653M c4653S 1) c4653t.values = true := by
  decide +kernel
noncomputable def c4653 : VerifiedNonhalting4 := ⟨c4653M,
  GhostNGram.check_neverHalts c4653M c4653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4653t_closed)⟩
noncomputable def c4654M : Machine 4 := unpackMachine4 17387999217
noncomputable def c4654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0cccfef3f8cff0fcbcfdf0c80f100c3c3033f7c3e
noncomputable def c4654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4654t⟩
theorem c4654t_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654t.values = true := by
  decide +kernel
noncomputable def c4654 : VerifiedNonhalting4 := ⟨c4654M,
  GhostNGram.check_neverHalts c4654M c4654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4654t_closed)⟩
noncomputable def c4655M : Machine 4 := unpackMachine4 17451847217
noncomputable def c4655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fccfef3fbc33f0c83f200c3c3103c7c3e
noncomputable def c4655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4655t⟩
theorem c4655t_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655t.values = true := by
  decide +kernel
noncomputable def c4655 : VerifiedNonhalting4 := ⟨c4655M,
  GhostNGram.check_neverHalts c4655M c4655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4655t_closed)⟩
noncomputable def c4656M : Machine 4 := unpackMachine4 17707847337
noncomputable def c4656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2f0cbf32ff33ccc3f300f1fc3030c3c30c0c00c000cf030ccc
noncomputable def c4656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffff3f0fccfffccfffef0cff3effcbc3ef3fbcf3
noncomputable def c4656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4656tl c4656tr
noncomputable def c4656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4656t⟩
theorem c4656tl_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656tl.values = true := by
  decide +kernel
theorem c4656tr_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656tr.values = true := by
  decide +kernel
theorem c4656t_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4656tl c4656tr (by decide +kernel) c4656tl_closed c4656tr_closed
noncomputable def c4656 : VerifiedNonhalting4 := ⟨c4656M,
  GhostNGram.check_neverHalts c4656M c4656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4656t_closed)⟩
noncomputable def c4657M : Machine 4 := unpackMachine4 17707847397
noncomputable def c4657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff3cfff3ff0ffc3ef0cc33ff3cbc3233cbccc00c0ccc03c43f2
noncomputable def c4657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4657t⟩
theorem c4657t_closed : every (GhostNGram.checkLocal c4657M c4657S 1) c4657t.values = true := by
  decide +kernel
noncomputable def c4657 : VerifiedNonhalting4 := ⟨c4657M,
  GhostNGram.check_neverHalts c4657M c4657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4657t_closed)⟩
noncomputable def c4658M : Machine 4 := unpackMachine4 17707847537
noncomputable def c4658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3cfc00c03f033f03fc
noncomputable def c4658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333ffcfef0c83f2f0fbffe
noncomputable def c4658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4658tl c4658tr
noncomputable def c4658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4658t⟩
theorem c4658tl_closed : every (GhostNGram.checkLocal c4658M c4658S 1) c4658tl.values = true := by
  decide +kernel
theorem c4658tr_closed : every (GhostNGram.checkLocal c4658M c4658S 1) c4658tr.values = true := by
  decide +kernel
theorem c4658t_closed : every (GhostNGram.checkLocal c4658M c4658S 1) c4658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4658tl c4658tr (by decide +kernel) c4658tl_closed c4658tr_closed
noncomputable def c4658 : VerifiedNonhalting4 := ⟨c4658M,
  GhostNGram.check_neverHalts c4658M c4658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4658t_closed)⟩
noncomputable def c4659M : Machine 4 := unpackMachine4 17707847597
noncomputable def c4659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffcfef0cc3fff0fbc320fcbcfc00c0cfc03c4cfe
noncomputable def c4659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4659t⟩
theorem c4659t_closed : every (GhostNGram.checkLocal c4659M c4659S 1) c4659t.values = true := by
  decide +kernel
noncomputable def c4659 : VerifiedNonhalting4 := ⟨c4659M,
  GhostNGram.check_neverHalts c4659M c4659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4659t_closed)⟩
noncomputable def c4660M : Machine 4 := unpackMachine4 16751047217
noncomputable def c4660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef00fcf10fc80f100c303033c7c3e
noncomputable def c4660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4660t⟩
theorem c4660t_closed : every (GhostNGram.checkLocal c4660M c4660S 1) c4660t.values = true := by
  decide +kernel
noncomputable def c4660 : VerifiedNonhalting4 := ⟨c4660M,
  GhostNGram.check_neverHalts c4660M c4660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4660t_closed)⟩
noncomputable def c4661M : Machine 4 := unpackMachine4 16815047217
noncomputable def c4661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fc3f2f0fbc03f0c8cf200c303103c7cf2
noncomputable def c4661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4661t⟩
theorem c4661t_closed : every (GhostNGram.checkLocal c4661M c4661S 1) c4661t.values = true := by
  decide +kernel
noncomputable def c4661 : VerifiedNonhalting4 := ⟨c4661M,
  GhostNGram.check_neverHalts c4661M c4661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4661t_closed)⟩
noncomputable def c4662M : Machine 4 := unpackMachine4 17071047337
noncomputable def c4662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fcbc3ef00fc0c00c000c30300f1
noncomputable def c4662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4662t⟩
theorem c4662t_closed : every (GhostNGram.checkLocal c4662M c4662S 1) c4662t.values = true := by
  decide +kernel
noncomputable def c4662 : VerifiedNonhalting4 := ⟨c4662M,
  GhostNGram.check_neverHalts c4662M c4662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4662t_closed)⟩
noncomputable def c4663M : Machine 4 := unpackMachine4 17071047397
noncomputable def c4663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc03ff0fbc0330fcc32f0cbc0c00c0c0c03c43f2
noncomputable def c4663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4663t⟩
theorem c4663t_closed : every (GhostNGram.checkLocal c4663M c4663S 1) c4663t.values = true := by
  decide +kernel
noncomputable def c4663 : VerifiedNonhalting4 := ⟨c4663M,
  GhostNGram.check_neverHalts c4663M c4663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4663t_closed)⟩
noncomputable def c4664M : Machine 4 := unpackMachine4 17071047537
noncomputable def c4664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c4664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfff3fbffef0c83f2f0fbc03
noncomputable def c4664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4664tl c4664tr
noncomputable def c4664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4664t⟩
theorem c4664tl_closed : every (GhostNGram.checkLocal c4664M c4664S 1) c4664tl.values = true := by
  decide +kernel
theorem c4664tr_closed : every (GhostNGram.checkLocal c4664M c4664S 1) c4664tr.values = true := by
  decide +kernel
theorem c4664t_closed : every (GhostNGram.checkLocal c4664M c4664S 1) c4664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4664tl c4664tr (by decide +kernel) c4664tl_closed c4664tr_closed
noncomputable def c4664 : VerifiedNonhalting4 := ⟨c4664M,
  GhostNGram.check_neverHalts c4664M c4664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4664t_closed)⟩
noncomputable def c4665M : Machine 4 := unpackMachine4 17071047597
noncomputable def c4665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3ef00c0ff03c43f200c0c3cf0f0c3e
noncomputable def c4665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4665t⟩
theorem c4665t_closed : every (GhostNGram.checkLocal c4665M c4665S 1) c4665t.values = true := by
  decide +kernel
noncomputable def c4665 : VerifiedNonhalting4 := ⟨c4665M,
  GhostNGram.check_neverHalts c4665M c4665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4665t_closed)⟩
noncomputable def c4666M : Machine 4 := unpackMachine4 17391063217
noncomputable def c4666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf337c3203c70f100c3c3000c700d
noncomputable def c4666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0ccc3f33ffff20fcb3f23fcbc3e
noncomputable def c4666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4666tl c4666tr
noncomputable def c4666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4666t⟩
theorem c4666tl_closed : every (GhostNGram.checkLocal c4666M c4666S 1) c4666tl.values = true := by
  decide +kernel
theorem c4666tr_closed : every (GhostNGram.checkLocal c4666M c4666S 1) c4666tr.values = true := by
  decide +kernel
theorem c4666t_closed : every (GhostNGram.checkLocal c4666M c4666S 1) c4666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4666tl c4666tr (by decide +kernel) c4666tl_closed c4666tr_closed
noncomputable def c4666 : VerifiedNonhalting4 := ⟨c4666M,
  GhostNGram.check_neverHalts c4666M c4666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4666t_closed)⟩
noncomputable def c4667M : Machine 4 := unpackMachine4 17391071217
noncomputable def c4667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffc3effcb03e30cf3f2f3343f2c3c4030f0c00f13334ff2
noncomputable def c4667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4667t⟩
theorem c4667t_closed : every (GhostNGram.checkLocal c4667M c4667S 1) c4667t.values = true := by
  decide +kernel
noncomputable def c4667 : VerifiedNonhalting4 := ⟨c4667M,
  GhostNGram.check_neverHalts c4667M c4667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4667t_closed)⟩
noncomputable def c4668M : Machine 4 := unpackMachine4 17391079217
noncomputable def c4668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff03f33ffc3e3fcbff2f0cc3f2f334c32c3c4030f0c00f133373f2
noncomputable def c4668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4668t⟩
theorem c4668t_closed : every (GhostNGram.checkLocal c4668M c4668S 1) c4668t.values = true := by
  decide +kernel
noncomputable def c4668 : VerifiedNonhalting4 := ⟨c4668M,
  GhostNGram.check_neverHalts c4668M c4668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4668t_closed)⟩
noncomputable def c4669M : Machine 4 := unpackMachine4 17391103217
noncomputable def c4669tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3bf14d35000e3c5b4d4ed58003c2500018a6a87400062daa1d01da01e2cb4000000328100014d50a05b19e1f87d000000000601ab480001806c6601e1f600005b54281
noncomputable def c4669tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xed8bf149eb3b623c5a7ac003d3546973b56000120c0038003697000f6d51a5c076800058e01db8a6a34800000653823b623c3f134ed8bf0fc4d0001aa14e08076e2da8d2
noncomputable def c4669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31912331845) c4669tl c4669tr
noncomputable def c4669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc5b58a6b0fc00781e2d6d529aa3f147e1e3c3c0018000), (unpackWindows 5 3 5 0x1db101da76ac0038000), c4669t⟩
theorem c4669tl_closed : every (GhostNGram.checkLocal c4669M c4669S 2) c4669tl.values = true := by
  decide +kernel
theorem c4669tr_closed : every (GhostNGram.checkLocal c4669M c4669S 2) c4669tr.values = true := by
  decide +kernel
theorem c4669t_closed : every (GhostNGram.checkLocal c4669M c4669S 2) c4669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31912331845) c4669tl c4669tr (by decide +kernel) c4669tl_closed c4669tr_closed
noncomputable def c4669 : VerifiedNonhalting4 := ⟨c4669M,
  GhostNGram.check_neverHalts c4669M c4669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4669t_closed)⟩
noncomputable def c4670M : Machine 4 := unpackMachine4 17391119217
noncomputable def c4670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcf3ffcffc3ff0fbc330cffcf2f0c8cf23334030f0c00f1f3343f2
noncomputable def c4670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4670t⟩
theorem c4670t_closed : every (GhostNGram.checkLocal c4670M c4670S 1) c4670t.values = true := by
  decide +kernel
noncomputable def c4670 : VerifiedNonhalting4 := ⟨c4670M,
  GhostNGram.check_neverHalts c4670M c4670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4670t_closed)⟩
noncomputable def c4671M : Machine 4 := unpackMachine4 17391143217
noncomputable def c4671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3f33f83f2f0fbcfef3f7c3d33f7c3100c3c3003c7c32
noncomputable def c4671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4671t⟩
theorem c4671t_closed : every (GhostNGram.checkLocal c4671M c4671S 1) c4671t.values = true := by
  decide +kernel
noncomputable def c4671 : VerifiedNonhalting4 := ⟨c4671M,
  GhostNGram.check_neverHalts c4671M c4671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4671t_closed)⟩
noncomputable def c4672M : Machine 4 := unpackMachine4 17391151217
noncomputable def c4672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fcbc3ef0cccfd00c3c3003c7cfd
noncomputable def c4672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4672t⟩
theorem c4672t_closed : every (GhostNGram.checkLocal c4672M c4672S 1) c4672t.values = true := by
  decide +kernel
noncomputable def c4672 : VerifiedNonhalting4 := ⟨c4672M,
  GhostNGram.check_neverHalts c4672M c4672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4672t_closed)⟩
noncomputable def c4673M : Machine 4 := unpackMachine4 17391159217
noncomputable def c4673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fc3f2f0fbc3333f7cfd00c3c3003c7c32
noncomputable def c4673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4673t⟩
theorem c4673t_closed : every (GhostNGram.checkLocal c4673M c4673S 1) c4673t.values = true := by
  decide +kernel
noncomputable def c4673 : VerifiedNonhalting4 := ⟨c4673M,
  GhostNGram.check_neverHalts c4673M c4673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4673t_closed)⟩
noncomputable def c4674M : Machine 4 := unpackMachine4 17391183217
noncomputable def c4674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c4674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc33f0fbcfefffbc3f
noncomputable def c4674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4674tl c4674tr
noncomputable def c4674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4674t⟩
theorem c4674tl_closed : every (GhostNGram.checkLocal c4674M c4674S 1) c4674tl.values = true := by
  decide +kernel
theorem c4674tr_closed : every (GhostNGram.checkLocal c4674M c4674S 1) c4674tr.values = true := by
  decide +kernel
theorem c4674t_closed : every (GhostNGram.checkLocal c4674M c4674S 1) c4674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4674tl c4674tr (by decide +kernel) c4674tl_closed c4674tr_closed
noncomputable def c4674 : VerifiedNonhalting4 := ⟨c4674M,
  GhostNGram.check_neverHalts c4674M c4674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4674t_closed)⟩
noncomputable def c4675M : Machine 4 := unpackMachine4 17391191217
noncomputable def c4675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef0cfcfd0fc80f100c3c3033f7c3e
noncomputable def c4675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4675t⟩
theorem c4675t_closed : every (GhostNGram.checkLocal c4675M c4675S 1) c4675t.values = true := by
  decide +kernel
noncomputable def c4675 : VerifiedNonhalting4 := ⟨c4675M,
  GhostNGram.check_neverHalts c4675M c4675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4675t_closed)⟩
noncomputable def c4676M : Machine 4 := unpackMachine4 17391199217
noncomputable def c4676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffc3ff3fbc3333ffc3ef0c83f233f4030f0c00f1f3f4cfe
noncomputable def c4676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4676t⟩
theorem c4676t_closed : every (GhostNGram.checkLocal c4676M c4676S 1) c4676t.values = true := by
  decide +kernel
noncomputable def c4676 : VerifiedNonhalting4 := ⟨c4676M,
  GhostNGram.check_neverHalts c4676M c4676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4676t_closed)⟩
noncomputable def c4677M : Machine 4 := unpackMachine4 17455047217
noncomputable def c4677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fccfef3fbc33f0c83f200c3c3103c7c3e
noncomputable def c4677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4677t⟩
theorem c4677t_closed : every (GhostNGram.checkLocal c4677M c4677S 1) c4677t.values = true := by
  decide +kernel
noncomputable def c4677 : VerifiedNonhalting4 := ⟨c4677M,
  GhostNGram.check_neverHalts c4677M c4677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4677t_closed)⟩
noncomputable def c4678M : Machine 4 := unpackMachine4 17711047337
noncomputable def c4678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2f0cbf32ff33ccc3f300f1fc3030c3c30c0c00c000cf030ccc
noncomputable def c4678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffff3f0fccfffccfffef0cff3effcbc3ef3fbcf3
noncomputable def c4678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4678tl c4678tr
noncomputable def c4678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4678t⟩
theorem c4678tl_closed : every (GhostNGram.checkLocal c4678M c4678S 1) c4678tl.values = true := by
  decide +kernel
theorem c4678tr_closed : every (GhostNGram.checkLocal c4678M c4678S 1) c4678tr.values = true := by
  decide +kernel
theorem c4678t_closed : every (GhostNGram.checkLocal c4678M c4678S 1) c4678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4678tl c4678tr (by decide +kernel) c4678tl_closed c4678tr_closed
noncomputable def c4678 : VerifiedNonhalting4 := ⟨c4678M,
  GhostNGram.check_neverHalts c4678M c4678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4678t_closed)⟩
noncomputable def c4679M : Machine 4 := unpackMachine4 17711047397
noncomputable def c4679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff3cfff3ff0ffc3ef0cc33ff3cbc3233cbccc00c0ccc03c43f2
noncomputable def c4679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4679t⟩
theorem c4679t_closed : every (GhostNGram.checkLocal c4679M c4679S 1) c4679t.values = true := by
  decide +kernel
noncomputable def c4679 : VerifiedNonhalting4 := ⟨c4679M,
  GhostNGram.check_neverHalts c4679M c4679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4679t_closed)⟩
noncomputable def c4680M : Machine 4 := unpackMachine4 17711047537
noncomputable def c4680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c4680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc33f0fbcfefffbc3f
noncomputable def c4680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4680tl c4680tr
noncomputable def c4680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4680t⟩
theorem c4680tl_closed : every (GhostNGram.checkLocal c4680M c4680S 1) c4680tl.values = true := by
  decide +kernel
theorem c4680tr_closed : every (GhostNGram.checkLocal c4680M c4680S 1) c4680tr.values = true := by
  decide +kernel
theorem c4680t_closed : every (GhostNGram.checkLocal c4680M c4680S 1) c4680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4680tl c4680tr (by decide +kernel) c4680tl_closed c4680tr_closed
noncomputable def c4680 : VerifiedNonhalting4 := ⟨c4680M,
  GhostNGram.check_neverHalts c4680M c4680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4680t_closed)⟩
noncomputable def c4681M : Machine 4 := unpackMachine4 17711047597
noncomputable def c4681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0ffcfef0cccfff0fbc320fcbcfc00c0cfc03c4cfe
noncomputable def c4681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4681t⟩
theorem c4681t_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681t.values = true := by
  decide +kernel
noncomputable def c4681 : VerifiedNonhalting4 := ⟨c4681M,
  GhostNGram.check_neverHalts c4681M c4681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4681t_closed)⟩
noncomputable def c4682M : Machine 4 := unpackMachine4 16693447237
noncomputable def c4682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffff2cfc8ff2f0f80f1c3c4ccc00c300cf3303f2
noncomputable def c4682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4682t⟩
theorem c4682t_closed : every (GhostNGram.checkLocal c4682M c4682S 1) c4682t.values = true := by
  decide +kernel
noncomputable def c4682 : VerifiedNonhalting4 := ⟨c4682M,
  GhostNGram.check_neverHalts c4682M c4682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4682t_closed)⟩
noncomputable def c4683M : Machine 4 := unpackMachine4 16693455257
noncomputable def c4683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffff2cfc8ff2f0fb0f1c037ccc00c0ccc03c43f2
noncomputable def c4683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4683t⟩
theorem c4683t_closed : every (GhostNGram.checkLocal c4683M c4683S 1) c4683t.values = true := by
  decide +kernel
noncomputable def c4683 : VerifiedNonhalting4 := ⟨c4683M,
  GhostNGram.check_neverHalts c4683M c4683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4683t_closed)⟩
noncomputable def c4684M : Machine 4 := unpackMachine4 16693495257
noncomputable def c4684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf8cff03343f2f0f80f1c03433000c0c30333330d
noncomputable def c4684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4684t⟩
theorem c4684t_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684t.values = true := by
  decide +kernel
noncomputable def c4684 : VerifiedNonhalting4 := ⟨c4684M,
  GhostNGram.check_neverHalts c4684M c4684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4684t_closed)⟩
noncomputable def c4685M : Machine 4 := unpackMachine4 16693503257
noncomputable def c4685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc340f10fc700d3f30c3100c03f03330f31
noncomputable def c4685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3fbffe33fff3ecf343f2f0f80fe
noncomputable def c4685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4685tl c4685tr
noncomputable def c4685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4685t⟩
theorem c4685tl_closed : every (GhostNGram.checkLocal c4685M c4685S 1) c4685tl.values = true := by
  decide +kernel
theorem c4685tr_closed : every (GhostNGram.checkLocal c4685M c4685S 1) c4685tr.values = true := by
  decide +kernel
theorem c4685t_closed : every (GhostNGram.checkLocal c4685M c4685S 1) c4685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4685tl c4685tr (by decide +kernel) c4685tl_closed c4685tr_closed
noncomputable def c4685 : VerifiedNonhalting4 := ⟨c4685M,
  GhostNGram.check_neverHalts c4685M c4685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4685t_closed)⟩
noncomputable def c4686M : Machine 4 := unpackMachine4 16693543257
noncomputable def c4686tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff33ccc0f333cc3fc3ff000c03f0cfc0ccc
noncomputable def c4686tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f7ff1c0f4c3d0fc73f1f0c40f1c3c4ff1
noncomputable def c4686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c4686tll c4686tlr
noncomputable def c4686trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2f0f83f2cfc8ff2cff4ffd33f7cfd0ff7ffd
noncomputable def c4686trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe33ffcff0ffb3fec3f8cfef3f8ffe
noncomputable def c4686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c4686trl c4686trr
noncomputable def c4686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4686tl c4686tr
noncomputable def c4686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4686t⟩
theorem c4686tll_closed : every (GhostNGram.checkLocal c4686M c4686S 1) c4686tll.values = true := by
  decide +kernel
theorem c4686tlr_closed : every (GhostNGram.checkLocal c4686M c4686S 1) c4686tlr.values = true := by
  decide +kernel
theorem c4686tl_closed : every (GhostNGram.checkLocal c4686M c4686S 1) c4686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c4686tll c4686tlr (by decide +kernel) c4686tll_closed c4686tlr_closed
theorem c4686trl_closed : every (GhostNGram.checkLocal c4686M c4686S 1) c4686trl.values = true := by
  decide +kernel
theorem c4686trr_closed : every (GhostNGram.checkLocal c4686M c4686S 1) c4686trr.values = true := by
  decide +kernel
theorem c4686tr_closed : every (GhostNGram.checkLocal c4686M c4686S 1) c4686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c4686trl c4686trr (by decide +kernel) c4686trl_closed c4686trr_closed
theorem c4686t_closed : every (GhostNGram.checkLocal c4686M c4686S 1) c4686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4686tl c4686tr (by decide +kernel) c4686tl_closed c4686tr_closed
noncomputable def c4686 : VerifiedNonhalting4 := ⟨c4686M,
  GhostNGram.check_neverHalts c4686M c4686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4686t_closed)⟩
noncomputable def c4687M : Machine 4 := unpackMachine4 16693575257
noncomputable def c4687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3f300f10fc4ff000c0cf00fc0ccc
noncomputable def c4687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffc3e0ff73fd0fcbcfe
noncomputable def c4687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4687tl c4687tr
noncomputable def c4687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4687t⟩
theorem c4687tl_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687tl.values = true := by
  decide +kernel
theorem c4687tr_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687tr.values = true := by
  decide +kernel
theorem c4687t_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4687tl c4687tr (by decide +kernel) c4687tl_closed c4687tr_closed
noncomputable def c4687 : VerifiedNonhalting4 := ⟨c4687M,
  GhostNGram.check_neverHalts c4687M c4687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4687t_closed)⟩
noncomputable def c4688M : Machine 4 := unpackMachine4 16693583257
noncomputable def c4688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d33c43f13fc4fcc00c03f033300f1
noncomputable def c4688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffcfecff43f2f0f83fe
noncomputable def c4688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4688tl c4688tr
noncomputable def c4688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4688t⟩
theorem c4688tl_closed : every (GhostNGram.checkLocal c4688M c4688S 1) c4688tl.values = true := by
  decide +kernel
theorem c4688tr_closed : every (GhostNGram.checkLocal c4688M c4688S 1) c4688tr.values = true := by
  decide +kernel
theorem c4688t_closed : every (GhostNGram.checkLocal c4688M c4688S 1) c4688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4688tl c4688tr (by decide +kernel) c4688tl_closed c4688tr_closed
noncomputable def c4688 : VerifiedNonhalting4 := ⟨c4688M,
  GhostNGram.check_neverHalts c4688M c4688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4688t_closed)⟩
noncomputable def c4689M : Machine 4 := unpackMachine4 16693455277
noncomputable def c4689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc43cd0f30fcc03c4ff00330cf000c00f00fc0ccc
noncomputable def c4689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fecffbffe03fb0fe00fb03ef0fbcfe
noncomputable def c4689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4689tl c4689tr
noncomputable def c4689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4689t⟩
theorem c4689tl_closed : every (GhostNGram.checkLocal c4689M c4689S 1) c4689tl.values = true := by
  decide +kernel
theorem c4689tr_closed : every (GhostNGram.checkLocal c4689M c4689S 1) c4689tr.values = true := by
  decide +kernel
theorem c4689t_closed : every (GhostNGram.checkLocal c4689M c4689S 1) c4689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4689tl c4689tr (by decide +kernel) c4689tl_closed c4689tr_closed
noncomputable def c4689 : VerifiedNonhalting4 := ⟨c4689M,
  GhostNGram.check_neverHalts c4689M c4689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4689t_closed)⟩
noncomputable def c4690M : Machine 4 := unpackMachine4 16693471277
noncomputable def c4690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f10fc43cd3fc0ccc00c0cf00fc0fcc
noncomputable def c4690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffcffbffe33ffcfef0f80fec3f83fe
noncomputable def c4690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4690tl c4690tr
noncomputable def c4690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4690t⟩
theorem c4690tl_closed : every (GhostNGram.checkLocal c4690M c4690S 1) c4690tl.values = true := by
  decide +kernel
theorem c4690tr_closed : every (GhostNGram.checkLocal c4690M c4690S 1) c4690tr.values = true := by
  decide +kernel
theorem c4690t_closed : every (GhostNGram.checkLocal c4690M c4690S 1) c4690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4690tl c4690tr (by decide +kernel) c4690tl_closed c4690tr_closed
noncomputable def c4690 : VerifiedNonhalting4 := ⟨c4690M,
  GhostNGram.check_neverHalts c4690M c4690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4690t_closed)⟩
noncomputable def c4691M : Machine 4 := unpackMachine4 16693479277
noncomputable def c4691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc803e0fc4fcc03c43cd3330ff00330cf000c00f00fc03cc
noncomputable def c4691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fcffefff8cff0ff8cfef3f80fe30fbc3ec3fb3fe
noncomputable def c4691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4691tl c4691tr
noncomputable def c4691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4691t⟩
theorem c4691tl_closed : every (GhostNGram.checkLocal c4691M c4691S 1) c4691tl.values = true := by
  decide +kernel
theorem c4691tr_closed : every (GhostNGram.checkLocal c4691M c4691S 1) c4691tr.values = true := by
  decide +kernel
theorem c4691t_closed : every (GhostNGram.checkLocal c4691M c4691S 1) c4691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4691tl c4691tr (by decide +kernel) c4691tl_closed c4691tr_closed
noncomputable def c4691 : VerifiedNonhalting4 := ⟨c4691M,
  GhostNGram.check_neverHalts c4691M c4691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4691t_closed)⟩
noncomputable def c4692M : Machine 4 := unpackMachine4 16693495277
noncomputable def c4692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23f300f10f34ff000c033033c0ccc
noncomputable def c4692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffcffbffe33ff0fef0fb33efcfbcfe
noncomputable def c4692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4692tl c4692tr
noncomputable def c4692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4692t⟩
theorem c4692tl_closed : every (GhostNGram.checkLocal c4692M c4692S 1) c4692tl.values = true := by
  decide +kernel
theorem c4692tr_closed : every (GhostNGram.checkLocal c4692M c4692S 1) c4692tr.values = true := by
  decide +kernel
theorem c4692t_closed : every (GhostNGram.checkLocal c4692M c4692S 1) c4692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4692tl c4692tr (by decide +kernel) c4692tl_closed c4692tr_closed
noncomputable def c4692 : VerifiedNonhalting4 := ⟨c4692M,
  GhostNGram.check_neverHalts c4692M c4692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4692t_closed)⟩
noncomputable def c4693M : Machine 4 := unpackMachine4 16693535277
noncomputable def c4693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fcb03ef0f80f100c0cf033303fd
noncomputable def c4693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4693t⟩
theorem c4693t_closed : every (GhostNGram.checkLocal c4693M c4693S 1) c4693t.values = true := by
  decide +kernel
noncomputable def c4693 : VerifiedNonhalting4 := ⟨c4693M,
  GhostNGram.check_neverHalts c4693M c4693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4693t_closed)⟩
noncomputable def c4694M : Machine 4 := unpackMachine4 16693543277
noncomputable def c4694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f43f1f0f7c313f33fcc03c7cccffc0ccc0fc003033c3cf03fc03cc
noncomputable def c4694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cff0ff8cfef3fb3fe03fb03ef0fbffd0ff4ffd0fcb0fe
noncomputable def c4694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4694tl c4694tr
noncomputable def c4694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4694t⟩
theorem c4694tl_closed : every (GhostNGram.checkLocal c4694M c4694S 1) c4694tl.values = true := by
  decide +kernel
theorem c4694tr_closed : every (GhostNGram.checkLocal c4694M c4694S 1) c4694tr.values = true := by
  decide +kernel
theorem c4694t_closed : every (GhostNGram.checkLocal c4694M c4694S 1) c4694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4694tl c4694tr (by decide +kernel) c4694tl_closed c4694tr_closed
noncomputable def c4694 : VerifiedNonhalting4 := ⟨c4694M,
  GhostNGram.check_neverHalts c4694M c4694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4694t_closed)⟩
noncomputable def c4695M : Machine 4 := unpackMachine4 16693551277
noncomputable def c4695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd0fc8fcc03c43f13fc0ccc00c0cf00fc03cc
noncomputable def c4695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fff3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c4695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4695tl c4695tr
noncomputable def c4695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4695t⟩
theorem c4695tl_closed : every (GhostNGram.checkLocal c4695M c4695S 1) c4695tl.values = true := by
  decide +kernel
theorem c4695tr_closed : every (GhostNGram.checkLocal c4695M c4695S 1) c4695tr.values = true := by
  decide +kernel
theorem c4695t_closed : every (GhostNGram.checkLocal c4695M c4695S 1) c4695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4695tl c4695tr (by decide +kernel) c4695tl_closed c4695tr_closed
noncomputable def c4695 : VerifiedNonhalting4 := ⟨c4695M,
  GhostNGram.check_neverHalts c4695M c4695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4695t_closed)⟩
noncomputable def c4696M : Machine 4 := unpackMachine4 16693559277
noncomputable def c4696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fcb03ef0f80f100c0cf033303fd
noncomputable def c4696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4696t⟩
theorem c4696t_closed : every (GhostNGram.checkLocal c4696M c4696S 1) c4696t.values = true := by
  decide +kernel
noncomputable def c4696 : VerifiedNonhalting4 := ⟨c4696M,
  GhostNGram.check_neverHalts c4696M c4696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4696t_closed)⟩
noncomputable def c4697M : Machine 4 := unpackMachine4 16693575277
noncomputable def c4697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3f300f10fc4ff000c0cf00fc0ccc
noncomputable def c4697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffcfec0fbc3ec3fb3fe
noncomputable def c4697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4697tl c4697tr
noncomputable def c4697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4697t⟩
theorem c4697tl_closed : every (GhostNGram.checkLocal c4697M c4697S 1) c4697tl.values = true := by
  decide +kernel
theorem c4697tr_closed : every (GhostNGram.checkLocal c4697M c4697S 1) c4697tr.values = true := by
  decide +kernel
theorem c4697t_closed : every (GhostNGram.checkLocal c4697M c4697S 1) c4697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4697tl c4697tr (by decide +kernel) c4697tl_closed c4697tr_closed
noncomputable def c4697 : VerifiedNonhalting4 := ⟨c4697M,
  GhostNGram.check_neverHalts c4697M c4697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4697t_closed)⟩
noncomputable def c4698M : Machine 4 := unpackMachine4 16693583277
noncomputable def c4698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40f10fc4ccc00c0cf03fc0fcc
noncomputable def c4698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffcfec0fbc3ec3fb3fe
noncomputable def c4698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4698tl c4698tr
noncomputable def c4698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4698t⟩
theorem c4698tl_closed : every (GhostNGram.checkLocal c4698M c4698S 1) c4698tl.values = true := by
  decide +kernel
theorem c4698tr_closed : every (GhostNGram.checkLocal c4698M c4698S 1) c4698tr.values = true := by
  decide +kernel
theorem c4698t_closed : every (GhostNGram.checkLocal c4698M c4698S 1) c4698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4698tl c4698tr (by decide +kernel) c4698tl_closed c4698tr_closed
noncomputable def c4698 : VerifiedNonhalting4 := ⟨c4698M,
  GhostNGram.check_neverHalts c4698M c4698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4698t_closed)⟩
noncomputable def c4699M : Machine 4 := unpackMachine4 16693591277
noncomputable def c4699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffffe33ffcfef0fb0fecff83f203c43fd333003033c0ff03f3303e
noncomputable def c4699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4699t⟩
theorem c4699t_closed : every (GhostNGram.checkLocal c4699M c4699S 1) c4699t.values = true := by
  decide +kernel
noncomputable def c4699 : VerifiedNonhalting4 := ⟨c4699M,
  GhostNGram.check_neverHalts c4699M c4699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4699t_closed)⟩
noncomputable def c4700M : Machine 4 := unpackMachine4 16757447297
noncomputable def c4700tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0c8f0f10c0c800f1c3f30cfccc03c703cccc33003ccc03300030f00c000cc0c3300fcc
noncomputable def c4700tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303ffcc3fc03ff003fc003f300fc30ffccff830fe0cff8303ec0fc8c3f23c0f8f003
noncomputable def c4700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c4700tl c4700tr
noncomputable def c4700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c4700t⟩
theorem c4700tl_closed : every (GhostNGram.checkLocal c4700M c4700S 2) c4700tl.values = true := by
  decide +kernel
theorem c4700tr_closed : every (GhostNGram.checkLocal c4700M c4700S 2) c4700tr.values = true := by
  decide +kernel
theorem c4700t_closed : every (GhostNGram.checkLocal c4700M c4700S 2) c4700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c4700tl c4700tr (by decide +kernel) c4700tl_closed c4700tr_closed
noncomputable def c4700 : VerifiedNonhalting4 := ⟨c4700M,
  GhostNGram.check_neverHalts c4700M c4700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4700t_closed)⟩
noncomputable def c4701M : Machine 4 := unpackMachine4 16821447297
noncomputable def c4701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8c32f0c8cf2c0c40f100c0cccf3330f1
noncomputable def c4701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc0ffc3f33ffc3ecfc8ff2ffcbc03
noncomputable def c4701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4701tl c4701tr
noncomputable def c4701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4701t⟩
theorem c4701tl_closed : every (GhostNGram.checkLocal c4701M c4701S 1) c4701tl.values = true := by
  decide +kernel
theorem c4701tr_closed : every (GhostNGram.checkLocal c4701M c4701S 1) c4701tr.values = true := by
  decide +kernel
theorem c4701t_closed : every (GhostNGram.checkLocal c4701M c4701S 1) c4701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4701tl c4701tr (by decide +kernel) c4701tl_closed c4701tr_closed
noncomputable def c4701 : VerifiedNonhalting4 := ⟨c4701M,
  GhostNGram.check_neverHalts c4701M c4701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4701t_closed)⟩
noncomputable def c4702M : Machine 4 := unpackMachine4 16885447297
noncomputable def c4702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb03230c80f100c0cccf3330f1
noncomputable def c4702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff03f33fcc033fcbff2f0fbc03
noncomputable def c4702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4702tl c4702tr
noncomputable def c4702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4702t⟩
theorem c4702tl_closed : every (GhostNGram.checkLocal c4702M c4702S 1) c4702tl.values = true := by
  decide +kernel
theorem c4702tr_closed : every (GhostNGram.checkLocal c4702M c4702S 1) c4702tr.values = true := by
  decide +kernel
theorem c4702t_closed : every (GhostNGram.checkLocal c4702M c4702S 1) c4702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4702tl c4702tr (by decide +kernel) c4702tl_closed c4702tr_closed
noncomputable def c4702 : VerifiedNonhalting4 := ⟨c4702M,
  GhostNGram.check_neverHalts c4702M c4702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4702t_closed)⟩
noncomputable def c4703M : Machine 4 := unpackMachine4 17205447297
noncomputable def c4703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c70f130c8ccc00c00ccc333ccc
noncomputable def c4703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff00ff03f33ffc3e3fcbff230fbc03
noncomputable def c4703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4703tl c4703tr
noncomputable def c4703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4703t⟩
theorem c4703tl_closed : every (GhostNGram.checkLocal c4703M c4703S 1) c4703tl.values = true := by
  decide +kernel
theorem c4703tr_closed : every (GhostNGram.checkLocal c4703M c4703S 1) c4703tr.values = true := by
  decide +kernel
theorem c4703t_closed : every (GhostNGram.checkLocal c4703M c4703S 1) c4703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4703tl c4703tr (by decide +kernel) c4703tl_closed c4703tr_closed
noncomputable def c4703 : VerifiedNonhalting4 := ⟨c4703M,
  GhostNGram.check_neverHalts c4703M c4703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4703t_closed)⟩
noncomputable def c4704M : Machine 4 := unpackMachine4 17461447297
noncomputable def c4704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c83f203c7fccf0c70f1cf33ccc0f330cc00c00cc3330fcc
noncomputable def c4704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc0ff00ff03fc3fccfef3f8c3e3fcbff2f0fbc33
noncomputable def c4704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4704tl c4704tr
noncomputable def c4704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4704t⟩
theorem c4704tl_closed : every (GhostNGram.checkLocal c4704M c4704S 1) c4704tl.values = true := by
  decide +kernel
theorem c4704tr_closed : every (GhostNGram.checkLocal c4704M c4704S 1) c4704tr.values = true := by
  decide +kernel
theorem c4704t_closed : every (GhostNGram.checkLocal c4704M c4704S 1) c4704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4704tl c4704tr (by decide +kernel) c4704tl_closed c4704tr_closed
noncomputable def c4704 : VerifiedNonhalting4 := ⟨c4704M,
  GhostNGram.check_neverHalts c4704M c4704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4704t_closed)⟩
noncomputable def c4705M : Machine 4 := unpackMachine4 17845447297
noncomputable def c4705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc320fc80f13f33fccc3c7ccc0f330cc00c00cc33333cc
noncomputable def c4705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc0ff00ff03fc3fccfef3f8c3e3fcbff2f0fbc33
noncomputable def c4705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4705tl c4705tr
noncomputable def c4705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4705t⟩
theorem c4705tl_closed : every (GhostNGram.checkLocal c4705M c4705S 1) c4705tl.values = true := by
  decide +kernel
theorem c4705tr_closed : every (GhostNGram.checkLocal c4705M c4705S 1) c4705tr.values = true := by
  decide +kernel
theorem c4705t_closed : every (GhostNGram.checkLocal c4705M c4705S 1) c4705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4705tl c4705tr (by decide +kernel) c4705tl_closed c4705tr_closed
noncomputable def c4705 : VerifiedNonhalting4 := ⟨c4705M,
  GhostNGram.check_neverHalts c4705M c4705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4705t_closed)⟩
noncomputable def c4706M : Machine 4 := unpackMachine4 16693447337
noncomputable def c4706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3efcf80f100c030c33303f2
noncomputable def c4706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4706t⟩
theorem c4706t_closed : every (GhostNGram.checkLocal c4706M c4706S 1) c4706t.values = true := by
  decide +kernel
noncomputable def c4706 : VerifiedNonhalting4 := ⟨c4706M,
  GhostNGram.check_neverHalts c4706M c4706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4706t_closed)⟩
noncomputable def c4707M : Machine 4 := unpackMachine4 16693455357
noncomputable def c4707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3f83f2f0fbffe0fc4fcc03c43f000c00f0333030d
noncomputable def c4707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4707t⟩
theorem c4707t_closed : every (GhostNGram.checkLocal c4707M c4707S 1) c4707t.values = true := by
  decide +kernel
noncomputable def c4707 : VerifiedNonhalting4 := ⟨c4707M,
  GhostNGram.check_neverHalts c4707M c4707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4707t_closed)⟩
noncomputable def c4708M : Machine 4 := unpackMachine4 16693463357
noncomputable def c4708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c4030333030d
noncomputable def c4708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4708t⟩
theorem c4708t_closed : every (GhostNGram.checkLocal c4708M c4708S 1) c4708t.values = true := by
  decide +kernel
noncomputable def c4708 : VerifiedNonhalting4 := ⟨c4708M,
  GhostNGram.check_neverHalts c4708M c4708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4708t_closed)⟩
noncomputable def c4709M : Machine 4 := unpackMachine4 16693495357
noncomputable def c4709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3efcf830d00c0ccc03c43f2
noncomputable def c4709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4709t⟩
theorem c4709t_closed : every (GhostNGram.checkLocal c4709M c4709S 1) c4709t.values = true := by
  decide +kernel
noncomputable def c4709 : VerifiedNonhalting4 := ⟨c4709M,
  GhostNGram.check_neverHalts c4709M c4709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4709t_closed)⟩
noncomputable def c4710M : Machine 4 := unpackMachine4 16693535357
noncomputable def c4710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ff43f2f0f80f100c0cf0333033d
noncomputable def c4710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4710t⟩
theorem c4710t_closed : every (GhostNGram.checkLocal c4710M c4710S 1) c4710t.values = true := by
  decide +kernel
noncomputable def c4710 : VerifiedNonhalting4 := ⟨c4710M,
  GhostNGram.check_neverHalts c4710M c4710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4710t_closed)⟩
noncomputable def c4711M : Machine 4 := unpackMachine4 16693543357
noncomputable def c4711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffffe33ffcfe0fcbc3e0ff8ff133c43f13f300300fc0ccc03c433d
noncomputable def c4711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4711t⟩
theorem c4711t_closed : every (GhostNGram.checkLocal c4711M c4711S 1) c4711t.values = true := by
  decide +kernel
noncomputable def c4711 : VerifiedNonhalting4 := ⟨c4711M,
  GhostNGram.check_neverHalts c4711M c4711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4711t_closed)⟩
noncomputable def c4712M : Machine 4 := unpackMachine4 16693575357
noncomputable def c4712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3fbc3efcfbffe0cf40f10fc4ccc00c00f03f303f2
noncomputable def c4712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4712t⟩
theorem c4712t_closed : every (GhostNGram.checkLocal c4712M c4712S 1) c4712t.values = true := by
  decide +kernel
noncomputable def c4712 : VerifiedNonhalting4 := ⟨c4712M,
  GhostNGram.check_neverHalts c4712M c4712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4712t_closed)⟩
noncomputable def c4713M : Machine 4 := unpackMachine4 16693583357
noncomputable def c4713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3efcf833d00c0ccc03c43f2
noncomputable def c4713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4713t⟩
theorem c4713t_closed : every (GhostNGram.checkLocal c4713M c4713S 1) c4713t.values = true := by
  decide +kernel
noncomputable def c4713 : VerifiedNonhalting4 := ⟨c4713M,
  GhostNGram.check_neverHalts c4713M c4713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4713t_closed)⟩
noncomputable def c4714M : Machine 4 := unpackMachine4 16693447377
noncomputable def c4714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3f833efcfbffe0fc80f10fc4ccc00c00f03f33c3e
noncomputable def c4714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4714t⟩
theorem c4714t_closed : every (GhostNGram.checkLocal c4714M c4714S 1) c4714t.values = true := by
  decide +kernel
noncomputable def c4714 : VerifiedNonhalting4 := ⟨c4714M,
  GhostNGram.check_neverHalts c4714M c4714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4714t_closed)⟩
noncomputable def c4715M : Machine 4 := unpackMachine4 16757447397
noncomputable def c4715tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f33ccc0f303f000c303003c0ccc
noncomputable def c4715tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3c83f103c4cf1f3c7c32
noncomputable def c4715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c4715tll c4715tlr
noncomputable def c4715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33fc303fffbc030ffbff2f0fbcfe3ffbc3f
noncomputable def c4715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4715tl c4715tr
noncomputable def c4715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4715t⟩
theorem c4715tll_closed : every (GhostNGram.checkLocal c4715M c4715S 1) c4715tll.values = true := by
  decide +kernel
theorem c4715tlr_closed : every (GhostNGram.checkLocal c4715M c4715S 1) c4715tlr.values = true := by
  decide +kernel
theorem c4715tl_closed : every (GhostNGram.checkLocal c4715M c4715S 1) c4715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c4715tll c4715tlr (by decide +kernel) c4715tll_closed c4715tlr_closed
theorem c4715tr_closed : every (GhostNGram.checkLocal c4715M c4715S 1) c4715tr.values = true := by
  decide +kernel
theorem c4715t_closed : every (GhostNGram.checkLocal c4715M c4715S 1) c4715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4715tl c4715tr (by decide +kernel) c4715tl_closed c4715tr_closed
noncomputable def c4715 : VerifiedNonhalting4 := ⟨c4715M,
  GhostNGram.check_neverHalts c4715M c4715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4715t_closed)⟩
noncomputable def c4716M : Machine 4 := unpackMachine4 16821447397
noncomputable def c4716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcf3ffcffc3ff0fbc030cffcf2f0c8cf2c0c40303333ccc03c43f2
noncomputable def c4716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4716t⟩
theorem c4716t_closed : every (GhostNGram.checkLocal c4716M c4716S 1) c4716t.values = true := by
  decide +kernel
noncomputable def c4716 : VerifiedNonhalting4 := ⟨c4716M,
  GhostNGram.check_neverHalts c4716M c4716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4716t_closed)⟩
noncomputable def c4717M : Machine 4 := unpackMachine4 16885447397
noncomputable def c4717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcbc3233cbcf203c70f100c0cccf333032
noncomputable def c4717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff33f3cfff3ff00fc3fffcbc3e300c33f
noncomputable def c4717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4717tl c4717tr
noncomputable def c4717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4717t⟩
theorem c4717tl_closed : every (GhostNGram.checkLocal c4717M c4717S 1) c4717tl.values = true := by
  decide +kernel
theorem c4717tr_closed : every (GhostNGram.checkLocal c4717M c4717S 1) c4717tr.values = true := by
  decide +kernel
theorem c4717t_closed : every (GhostNGram.checkLocal c4717M c4717S 1) c4717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4717tl c4717tr (by decide +kernel) c4717tl_closed c4717tr_closed
noncomputable def c4717 : VerifiedNonhalting4 := ⟨c4717M,
  GhostNGram.check_neverHalts c4717M c4717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4717t_closed)⟩
noncomputable def c4718M : Machine 4 := unpackMachine4 17077447397
noncomputable def c4718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8c32f0c8cf23333ccc00c0c0cf0300f1
noncomputable def c4718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cfcf3ffcfcc3ff0fbc0300ffc3f
noncomputable def c4718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4718tl c4718tr
noncomputable def c4718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4718t⟩
theorem c4718tl_closed : every (GhostNGram.checkLocal c4718M c4718S 1) c4718tl.values = true := by
  decide +kernel
theorem c4718tr_closed : every (GhostNGram.checkLocal c4718M c4718S 1) c4718tr.values = true := by
  decide +kernel
theorem c4718t_closed : every (GhostNGram.checkLocal c4718M c4718S 1) c4718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4718tl c4718tr (by decide +kernel) c4718tl_closed c4718tr_closed
noncomputable def c4718 : VerifiedNonhalting4 := ⟨c4718M,
  GhostNGram.check_neverHalts c4718M c4718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4718t_closed)⟩
noncomputable def c4719M : Machine 4 := unpackMachine4 17205447397
noncomputable def c4719tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f33fcc03c4ccc00c00f00333ccc
noncomputable def c4719tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3fcbff200fbcf2f0cbf3233c83f2
noncomputable def c4719tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4719tll c4719tlr
noncomputable def c4719trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03f00c3033c0fffe3cfbf3ef3f8c03
noncomputable def c4719trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fff0fc3f0cfff3f
noncomputable def c4719tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c4719trl c4719trr
noncomputable def c4719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4719tl c4719tr
noncomputable def c4719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4719t⟩
theorem c4719tll_closed : every (GhostNGram.checkLocal c4719M c4719S 1) c4719tll.values = true := by
  decide +kernel
theorem c4719tlr_closed : every (GhostNGram.checkLocal c4719M c4719S 1) c4719tlr.values = true := by
  decide +kernel
theorem c4719tl_closed : every (GhostNGram.checkLocal c4719M c4719S 1) c4719tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4719tll c4719tlr (by decide +kernel) c4719tll_closed c4719tlr_closed
theorem c4719trl_closed : every (GhostNGram.checkLocal c4719M c4719S 1) c4719trl.values = true := by
  decide +kernel
theorem c4719trr_closed : every (GhostNGram.checkLocal c4719M c4719S 1) c4719trr.values = true := by
  decide +kernel
theorem c4719tr_closed : every (GhostNGram.checkLocal c4719M c4719S 1) c4719tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c4719trl c4719trr (by decide +kernel) c4719trl_closed c4719trr_closed
theorem c4719t_closed : every (GhostNGram.checkLocal c4719M c4719S 1) c4719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4719tl c4719tr (by decide +kernel) c4719tl_closed c4719tr_closed
noncomputable def c4719 : VerifiedNonhalting4 := ⟨c4719M,
  GhostNGram.check_neverHalts c4719M c4719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4719t_closed)⟩
noncomputable def c4720M : Machine 4 := unpackMachine4 17461447397
noncomputable def c4720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc8cf2f3c8ff133c43f1f0cbc313f33fccf3300300fc0ccc0f300f1
noncomputable def c4720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33fc333fffbc33f3fbff2f0f8cfe0ffbc3f
noncomputable def c4720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4720tl c4720tr
noncomputable def c4720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4720t⟩
theorem c4720tl_closed : every (GhostNGram.checkLocal c4720M c4720S 1) c4720tl.values = true := by
  decide +kernel
theorem c4720tr_closed : every (GhostNGram.checkLocal c4720M c4720S 1) c4720tr.values = true := by
  decide +kernel
theorem c4720t_closed : every (GhostNGram.checkLocal c4720M c4720S 1) c4720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4720tl c4720tr (by decide +kernel) c4720tl_closed c4720tr_closed
noncomputable def c4720 : VerifiedNonhalting4 := ⟨c4720M,
  GhostNGram.check_neverHalts c4720M c4720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4720t_closed)⟩
noncomputable def c4721M : Machine 4 := unpackMachine4 17717447397
noncomputable def c4721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff3cfff3ff0ffc3ef0cc33ff3cbc3233cbccc00c0ccc03c43f2
noncomputable def c4721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4721t⟩
theorem c4721t_closed : every (GhostNGram.checkLocal c4721M c4721S 1) c4721t.values = true := by
  decide +kernel
noncomputable def c4721 : VerifiedNonhalting4 := ⟨c4721M,
  GhostNGram.check_neverHalts c4721M c4721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4721t_closed)⟩
noncomputable def c4722M : Machine 4 := unpackMachine4 17845447397
noncomputable def c4722tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbfcc03c43cc00c0cccf330fcc
noncomputable def c4722tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbff2f0f83f203c8cf2f3c8ff2
noncomputable def c4722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4722tll c4722tlr
noncomputable def c4722trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc33f3f8ffefff8333
noncomputable def c4722trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c4722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c4722trl c4722trr
noncomputable def c4722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4722tl c4722tr
noncomputable def c4722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4722t⟩
theorem c4722tll_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722tll.values = true := by
  decide +kernel
theorem c4722tlr_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722tlr.values = true := by
  decide +kernel
theorem c4722tl_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4722tll c4722tlr (by decide +kernel) c4722tll_closed c4722tlr_closed
theorem c4722trl_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722trl.values = true := by
  decide +kernel
theorem c4722trr_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722trr.values = true := by
  decide +kernel
theorem c4722tr_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c4722trl c4722trr (by decide +kernel) c4722trl_closed c4722trr_closed
theorem c4722t_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4722tl c4722tr (by decide +kernel) c4722tl_closed c4722tr_closed
noncomputable def c4722 : VerifiedNonhalting4 := ⟨c4722M,
  GhostNGram.check_neverHalts c4722M c4722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4722t_closed)⟩
noncomputable def c4723M : Machine 4 := unpackMachine4 16693455437
noncomputable def c4723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4cfcf3f00f100f303c00c0c30f0c3c3c
noncomputable def c4723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffff2f0f8cff0fcb3f2c334ccdf334ff2
noncomputable def c4723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4723tl c4723tr
noncomputable def c4723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4723t⟩
theorem c4723tl_closed : every (GhostNGram.checkLocal c4723M c4723S 1) c4723tl.values = true := by
  decide +kernel
theorem c4723tr_closed : every (GhostNGram.checkLocal c4723M c4723S 1) c4723tr.values = true := by
  decide +kernel
theorem c4723t_closed : every (GhostNGram.checkLocal c4723M c4723S 1) c4723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4723tl c4723tr (by decide +kernel) c4723tl_closed c4723tr_closed
noncomputable def c4723 : VerifiedNonhalting4 := ⟨c4723M,
  GhostNGram.check_neverHalts c4723M c4723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4723t_closed)⟩
noncomputable def c4724M : Machine 4 := unpackMachine4 16693471437
noncomputable def c4724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03c43f13ff0cfcf3f3ffcffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c4724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffcffbcfe0ffbffe03fb03ef0fbfcd0f34fcd0fcb0fe
noncomputable def c4724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4724tl c4724tr
noncomputable def c4724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4724t⟩
theorem c4724tl_closed : every (GhostNGram.checkLocal c4724M c4724S 1) c4724tl.values = true := by
  decide +kernel
theorem c4724tr_closed : every (GhostNGram.checkLocal c4724M c4724S 1) c4724tr.values = true := by
  decide +kernel
theorem c4724t_closed : every (GhostNGram.checkLocal c4724M c4724S 1) c4724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4724tl c4724tr (by decide +kernel) c4724tl_closed c4724tr_closed
noncomputable def c4724 : VerifiedNonhalting4 := ⟨c4724M,
  GhostNGram.check_neverHalts c4724M c4724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4724t_closed)⟩
noncomputable def c4725M : Machine 4 := unpackMachine4 16693495437
noncomputable def c4725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c4725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3fbc3efcfbffeff343cd3f34ccdfff00f1f3343f2
noncomputable def c4725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4725tl c4725tr
noncomputable def c4725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4725t⟩
theorem c4725tl_closed : every (GhostNGram.checkLocal c4725M c4725S 1) c4725tl.values = true := by
  decide +kernel
theorem c4725tr_closed : every (GhostNGram.checkLocal c4725M c4725S 1) c4725tr.values = true := by
  decide +kernel
theorem c4725t_closed : every (GhostNGram.checkLocal c4725M c4725S 1) c4725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4725tl c4725tr (by decide +kernel) c4725tl_closed c4725tr_closed
noncomputable def c4725 : VerifiedNonhalting4 := ⟨c4725M,
  GhostNGram.check_neverHalts c4725M c4725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4725t_closed)⟩
noncomputable def c4726M : Machine 4 := unpackMachine4 16693511437
noncomputable def c4726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcf3f0ffc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c4726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3f8f3efcfbffef0fbfcd0fcbccd0fc4ccd3f3433e
noncomputable def c4726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4726tl c4726tr
noncomputable def c4726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4726t⟩
theorem c4726tl_closed : every (GhostNGram.checkLocal c4726M c4726S 1) c4726tl.values = true := by
  decide +kernel
theorem c4726tr_closed : every (GhostNGram.checkLocal c4726M c4726S 1) c4726tr.values = true := by
  decide +kernel
theorem c4726t_closed : every (GhostNGram.checkLocal c4726M c4726S 1) c4726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4726tl c4726tr (by decide +kernel) c4726tl_closed c4726tr_closed
noncomputable def c4726 : VerifiedNonhalting4 := ⟨c4726M,
  GhostNGram.check_neverHalts c4726M c4726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4726t_closed)⟩
noncomputable def c4727M : Machine 4 := unpackMachine4 16693535437
noncomputable def c4727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33fccfdf3f43f233f3cfc00c3c30f0f00f1
noncomputable def c4727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4727t⟩
theorem c4727t_closed : every (GhostNGram.checkLocal c4727M c4727S 1) c4727t.values = true := by
  decide +kernel
noncomputable def c4727 : VerifiedNonhalting4 := ⟨c4727M,
  GhostNGram.check_neverHalts c4727M c4727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4727t_closed)⟩
noncomputable def c4728M : Machine 4 := unpackMachine4 16693543437
noncomputable def c4728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c4728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccfef3f83f2f0f4cfdf3f7c3e
noncomputable def c4728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4728tl c4728tr
noncomputable def c4728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4728t⟩
theorem c4728tl_closed : every (GhostNGram.checkLocal c4728M c4728S 1) c4728tl.values = true := by
  decide +kernel
theorem c4728tr_closed : every (GhostNGram.checkLocal c4728M c4728S 1) c4728tr.values = true := by
  decide +kernel
theorem c4728t_closed : every (GhostNGram.checkLocal c4728M c4728S 1) c4728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4728tl c4728tr (by decide +kernel) c4728tl_closed c4728tr_closed
noncomputable def c4728 : VerifiedNonhalting4 := ⟨c4728M,
  GhostNGram.check_neverHalts c4728M c4728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4728t_closed)⟩
noncomputable def c4729M : Machine 4 := unpackMachine4 16693551437
noncomputable def c4729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33fccfdf3f43f233f3cfc00c3c30f0f00f1
noncomputable def c4729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4729t⟩
theorem c4729t_closed : every (GhostNGram.checkLocal c4729M c4729S 1) c4729t.values = true := by
  decide +kernel
noncomputable def c4729 : VerifiedNonhalting4 := ⟨c4729M,
  GhostNGram.check_neverHalts c4729M c4729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4729t_closed)⟩
noncomputable def c4730M : Machine 4 := unpackMachine4 16693575437
noncomputable def c4730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f8cfff3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c4730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4730t⟩
theorem c4730t_closed : every (GhostNGram.checkLocal c4730M c4730S 1) c4730t.values = true := by
  decide +kernel
noncomputable def c4730 : VerifiedNonhalting4 := ⟨c4730M,
  GhostNGram.check_neverHalts c4730M c4730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4730t_closed)⟩
noncomputable def c4731M : Machine 4 := unpackMachine4 16693583437
noncomputable def c4731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c4731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3fbffe33fc3f20ff4ffdfff7c3e
noncomputable def c4731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4731tl c4731tr
noncomputable def c4731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4731t⟩
theorem c4731tl_closed : every (GhostNGram.checkLocal c4731M c4731S 1) c4731tl.values = true := by
  decide +kernel
theorem c4731tr_closed : every (GhostNGram.checkLocal c4731M c4731S 1) c4731tr.values = true := by
  decide +kernel
theorem c4731t_closed : every (GhostNGram.checkLocal c4731M c4731S 1) c4731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4731tl c4731tr (by decide +kernel) c4731tl_closed c4731tr_closed
noncomputable def c4731 : VerifiedNonhalting4 := ⟨c4731M,
  GhostNGram.check_neverHalts c4731M c4731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4731t_closed)⟩
noncomputable def c4732M : Machine 4 := unpackMachine4 16693591437
noncomputable def c4732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c4732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcffefff8cfff0fbcfe33f7cfd0fc83fe
noncomputable def c4732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4732tl c4732tr
noncomputable def c4732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4732t⟩
theorem c4732tl_closed : every (GhostNGram.checkLocal c4732M c4732S 1) c4732tl.values = true := by
  decide +kernel
theorem c4732tr_closed : every (GhostNGram.checkLocal c4732M c4732S 1) c4732tr.values = true := by
  decide +kernel
theorem c4732t_closed : every (GhostNGram.checkLocal c4732M c4732S 1) c4732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4732tl c4732tr (by decide +kernel) c4732tl_closed c4732tr_closed
noncomputable def c4732 : VerifiedNonhalting4 := ⟨c4732M,
  GhostNGram.check_neverHalts c4732M c4732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4732t_closed)⟩
noncomputable def c4733M : Machine 4 := unpackMachine4 16693599437
noncomputable def c4733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c4733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3ffccfef3f43f2f0fbcfe
noncomputable def c4733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4733tl c4733tr
noncomputable def c4733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4733t⟩
theorem c4733tl_closed : every (GhostNGram.checkLocal c4733M c4733S 1) c4733tl.values = true := by
  decide +kernel
theorem c4733tr_closed : every (GhostNGram.checkLocal c4733M c4733S 1) c4733tr.values = true := by
  decide +kernel
theorem c4733t_closed : every (GhostNGram.checkLocal c4733M c4733S 1) c4733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4733tl c4733tr (by decide +kernel) c4733tl_closed c4733tr_closed
noncomputable def c4733 : VerifiedNonhalting4 := ⟨c4733M,
  GhostNGram.check_neverHalts c4733M c4733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4733t_closed)⟩
noncomputable def c4734M : Machine 4 := unpackMachine4 16693455457
noncomputable def c4734tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fc03f30fc33f0ff0ffc03f000c3030cfc303c
noncomputable def c4734tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7cf10fc73f103c70f13ff3ffc30c4cf1
noncomputable def c4734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c4734tll c4734tlr
noncomputable def c4734trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbfcd0fcb3f20f373cdf034ccdf334fcd
noncomputable def c4734trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe33ffcff0ffb3fe03fb0fef3f8ffe
noncomputable def c4734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4734trl c4734trr
noncomputable def c4734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c4734tl c4734tr
noncomputable def c4734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4734t⟩
theorem c4734tll_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734tll.values = true := by
  decide +kernel
theorem c4734tlr_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734tlr.values = true := by
  decide +kernel
theorem c4734tl_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c4734tll c4734tlr (by decide +kernel) c4734tll_closed c4734tlr_closed
theorem c4734trl_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734trl.values = true := by
  decide +kernel
theorem c4734trr_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734trr.values = true := by
  decide +kernel
theorem c4734tr_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4734trl c4734trr (by decide +kernel) c4734trl_closed c4734trr_closed
theorem c4734t_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c4734tl c4734tr (by decide +kernel) c4734tl_closed c4734tr_closed
noncomputable def c4734 : VerifiedNonhalting4 := ⟨c4734M,
  GhostNGram.check_neverHalts c4734M c4734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4734t_closed)⟩
noncomputable def c4735M : Machine 4 := unpackMachine4 16693495457
noncomputable def c4735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c7c3103c7cf10ff0f3c33f0c3c00c03f00cf0ffc
noncomputable def c4735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ffbcfe0ffbffef0fbfcd0fcbccdf034ccd3f34cfe
noncomputable def c4735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4735tl c4735tr
noncomputable def c4735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4735t⟩
theorem c4735tl_closed : every (GhostNGram.checkLocal c4735M c4735S 1) c4735tl.values = true := by
  decide +kernel
theorem c4735tr_closed : every (GhostNGram.checkLocal c4735M c4735S 1) c4735tr.values = true := by
  decide +kernel
theorem c4735t_closed : every (GhostNGram.checkLocal c4735M c4735S 1) c4735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4735tl c4735tr (by decide +kernel) c4735tl_closed c4735tr_closed
noncomputable def c4735 : VerifiedNonhalting4 := ⟨c4735M,
  GhostNGram.check_neverHalts c4735M c4735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4735t_closed)⟩
noncomputable def c4736M : Machine 4 := unpackMachine4 16693511457
noncomputable def c4736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc343f13037c0d33f0ffc00c00f003f00f1
noncomputable def c4736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffff3ef3fbffe30fbc3eff343f200f8f3e
noncomputable def c4736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4736tl c4736tr
noncomputable def c4736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4736t⟩
theorem c4736tl_closed : every (GhostNGram.checkLocal c4736M c4736S 1) c4736tl.values = true := by
  decide +kernel
theorem c4736tr_closed : every (GhostNGram.checkLocal c4736M c4736S 1) c4736tr.values = true := by
  decide +kernel
theorem c4736t_closed : every (GhostNGram.checkLocal c4736M c4736S 1) c4736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4736tl c4736tr (by decide +kernel) c4736tl_closed c4736tr_closed
noncomputable def c4736 : VerifiedNonhalting4 := ⟨c4736M,
  GhostNGram.check_neverHalts c4736M c4736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4736t_closed)⟩
noncomputable def c4737M : Machine 4 := unpackMachine4 16693535457
noncomputable def c4737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c4737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccfef3f83f2f0f4cfdf3f7c3e
noncomputable def c4737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4737tl c4737tr
noncomputable def c4737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4737t⟩
theorem c4737tl_closed : every (GhostNGram.checkLocal c4737M c4737S 1) c4737tl.values = true := by
  decide +kernel
theorem c4737tr_closed : every (GhostNGram.checkLocal c4737M c4737S 1) c4737tr.values = true := by
  decide +kernel
theorem c4737t_closed : every (GhostNGram.checkLocal c4737M c4737S 1) c4737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4737tl c4737tr (by decide +kernel) c4737tl_closed c4737tr_closed
noncomputable def c4737 : VerifiedNonhalting4 := ⟨c4737M,
  GhostNGram.check_neverHalts c4737M c4737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4737t_closed)⟩
noncomputable def c4738M : Machine 4 := unpackMachine4 16693543457
noncomputable def c4738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fccfef3f83f233f7cfdf0f80f1fff3c310ff003033f3cfc3ff3c3d
noncomputable def c4738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4738t⟩
theorem c4738t_closed : every (GhostNGram.checkLocal c4738M c4738S 1) c4738t.values = true := by
  decide +kernel
noncomputable def c4738 : VerifiedNonhalting4 := ⟨c4738M,
  GhostNGram.check_neverHalts c4738M c4738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4738t_closed)⟩
noncomputable def c4739M : Machine 4 := unpackMachine4 16693575457
noncomputable def c4739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c403033f3c3d
noncomputable def c4739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4739t⟩
theorem c4739t_closed : every (GhostNGram.checkLocal c4739M c4739S 1) c4739t.values = true := by
  decide +kernel
noncomputable def c4739 : VerifiedNonhalting4 := ⟨c4739M,
  GhostNGram.check_neverHalts c4739M c4739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4739t_closed)⟩
noncomputable def c4740M : Machine 4 := unpackMachine4 16693583457
noncomputable def c4740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c0cfc3ff03f1
noncomputable def c4740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffc3e3ff7ffd0fcbcfe
noncomputable def c4740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4740tl c4740tr
noncomputable def c4740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4740t⟩
theorem c4740tl_closed : every (GhostNGram.checkLocal c4740M c4740S 1) c4740tl.values = true := by
  decide +kernel
theorem c4740tr_closed : every (GhostNGram.checkLocal c4740M c4740S 1) c4740tr.values = true := by
  decide +kernel
theorem c4740t_closed : every (GhostNGram.checkLocal c4740M c4740S 1) c4740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4740tl c4740tr (by decide +kernel) c4740tl_closed c4740tr_closed
noncomputable def c4740 : VerifiedNonhalting4 := ⟨c4740M,
  GhostNGram.check_neverHalts c4740M c4740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4740t_closed)⟩
noncomputable def c4741M : Machine 4 := unpackMachine4 16693591457
noncomputable def c4741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f43f1f0f4cfd0ff0ffc00c03f033f00f1
noncomputable def c4741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcffefff8cff33fbcfefff43f2f0f83fe
noncomputable def c4741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4741tl c4741tr
noncomputable def c4741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4741t⟩
theorem c4741tl_closed : every (GhostNGram.checkLocal c4741M c4741S 1) c4741tl.values = true := by
  decide +kernel
theorem c4741tr_closed : every (GhostNGram.checkLocal c4741M c4741S 1) c4741tr.values = true := by
  decide +kernel
theorem c4741t_closed : every (GhostNGram.checkLocal c4741M c4741S 1) c4741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4741tl c4741tr (by decide +kernel) c4741tl_closed c4741tr_closed
noncomputable def c4741 : VerifiedNonhalting4 := ⟨c4741M,
  GhostNGram.check_neverHalts c4741M c4741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4741t_closed)⟩
noncomputable def c4742M : Machine 4 := unpackMachine4 16693599457
noncomputable def c4742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c403033f3c3d
noncomputable def c4742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4742t⟩
theorem c4742t_closed : every (GhostNGram.checkLocal c4742M c4742S 1) c4742t.values = true := by
  decide +kernel
noncomputable def c4742 : VerifiedNonhalting4 := ⟨c4742M,
  GhostNGram.check_neverHalts c4742M c4742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4742t_closed)⟩
noncomputable def c4743M : Machine 4 := unpackMachine4 16693447477
noncomputable def c4743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0f8cff03c403033f03f2
noncomputable def c4743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4743t⟩
theorem c4743t_closed : every (GhostNGram.checkLocal c4743M c4743S 1) c4743t.values = true := by
  decide +kernel
noncomputable def c4743 : VerifiedNonhalting4 := ⟨c4743M,
  GhostNGram.check_neverHalts c4743M c4743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4743t_closed)⟩
noncomputable def c4744M : Machine 4 := unpackMachine4 16757447497
noncomputable def c4744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f1fff00f133c7cfc0ff03f000c303033f0ffc
noncomputable def c4744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfe0fcbc3e0ffbc03
noncomputable def c4744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4744tl c4744tr
noncomputable def c4744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4744t⟩
theorem c4744tl_closed : every (GhostNGram.checkLocal c4744M c4744S 1) c4744tl.values = true := by
  decide +kernel
theorem c4744tr_closed : every (GhostNGram.checkLocal c4744M c4744S 1) c4744tr.values = true := by
  decide +kernel
theorem c4744t_closed : every (GhostNGram.checkLocal c4744M c4744S 1) c4744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4744tl c4744tr (by decide +kernel) c4744tl_closed c4744tr_closed
noncomputable def c4744 : VerifiedNonhalting4 := ⟨c4744M,
  GhostNGram.check_neverHalts c4744M c4744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4744t_closed)⟩
noncomputable def c4745M : Machine 4 := unpackMachine4 16821447497
noncomputable def c4745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffc3ef3c83f2f00c0f1f0cbcfc00c0cfcc0c4cf2
noncomputable def c4745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4745t⟩
theorem c4745t_closed : every (GhostNGram.checkLocal c4745M c4745S 1) c4745t.values = true := by
  decide +kernel
noncomputable def c4745 : VerifiedNonhalting4 := ⟨c4745M,
  GhostNGram.check_neverHalts c4745M c4745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4745t_closed)⟩
noncomputable def c4746M : Machine 4 := unpackMachine4 16885447497
noncomputable def c4746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb032f0c80f100c0cfcf3f30f1
noncomputable def c4746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc033fcbff2f0fbc03
noncomputable def c4746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4746tl c4746tr
noncomputable def c4746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4746t⟩
theorem c4746tl_closed : every (GhostNGram.checkLocal c4746M c4746S 1) c4746tl.values = true := by
  decide +kernel
theorem c4746tr_closed : every (GhostNGram.checkLocal c4746M c4746S 1) c4746tr.values = true := by
  decide +kernel
theorem c4746t_closed : every (GhostNGram.checkLocal c4746M c4746S 1) c4746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4746tl c4746tr (by decide +kernel) c4746tl_closed c4746tr_closed
noncomputable def c4746 : VerifiedNonhalting4 := ⟨c4746M,
  GhostNGram.check_neverHalts c4746M c4746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4746t_closed)⟩
noncomputable def c4747M : Machine 4 := unpackMachine4 17205447497
noncomputable def c4747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffc0330fbc3e30fc0f1f0c8cfc00c00fcf3f03f2
noncomputable def c4747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4747t⟩
theorem c4747t_closed : every (GhostNGram.checkLocal c4747M c4747S 1) c4747t.values = true := by
  decide +kernel
noncomputable def c4747 : VerifiedNonhalting4 := ⟨c4747M,
  GhostNGram.check_neverHalts c4747M c4747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4747t_closed)⟩
noncomputable def c4748M : Machine 4 := unpackMachine4 17461447497
noncomputable def c4748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffcf0c43fc00c0cfcf3f0ffc
noncomputable def c4748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfe0fcbc3e33fbc33
noncomputable def c4748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4748tl c4748tr
noncomputable def c4748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4748t⟩
theorem c4748tl_closed : every (GhostNGram.checkLocal c4748M c4748S 1) c4748tl.values = true := by
  decide +kernel
theorem c4748tr_closed : every (GhostNGram.checkLocal c4748M c4748S 1) c4748tr.values = true := by
  decide +kernel
theorem c4748t_closed : every (GhostNGram.checkLocal c4748M c4748S 1) c4748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4748tl c4748tr (by decide +kernel) c4748tl_closed c4748tr_closed
noncomputable def c4748 : VerifiedNonhalting4 := ⟨c4748M,
  GhostNGram.check_neverHalts c4748M c4748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4748t_closed)⟩
noncomputable def c4749M : Machine 4 := unpackMachine4 17845447497
noncomputable def c4749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcfef0f8cfef0cfc32fff00f10ff003033f3cfc3ff03f2
noncomputable def c4749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4749t⟩
theorem c4749t_closed : every (GhostNGram.checkLocal c4749M c4749S 1) c4749t.values = true := by
  decide +kernel
noncomputable def c4749 : VerifiedNonhalting4 := ⟨c4749M,
  GhostNGram.check_neverHalts c4749M c4749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4749t_closed)⟩
noncomputable def c4750M : Machine 4 := unpackMachine4 16693447537
noncomputable def c4750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfe0fcbc3efff8ffc03c4cfc00c03f00ff03f1
noncomputable def c4750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4750t⟩
theorem c4750t_closed : every (GhostNGram.checkLocal c4750M c4750S 1) c4750t.values = true := by
  decide +kernel
noncomputable def c4750 : VerifiedNonhalting4 := ⟨c4750M,
  GhostNGram.check_neverHalts c4750M c4750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4750t_closed)⟩
noncomputable def c4751M : Machine 4 := unpackMachine4 16693455557
noncomputable def c4751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3f83f2f0fbffe0fc4ffc03c4cfc00c00fc0ff03cd
noncomputable def c4751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4751t⟩
theorem c4751t_closed : every (GhostNGram.checkLocal c4751M c4751S 1) c4751t.values = true := by
  decide +kernel
noncomputable def c4751 : VerifiedNonhalting4 := ⟨c4751M,
  GhostNGram.check_neverHalts c4751M c4751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4751t_closed)⟩
noncomputable def c4752M : Machine 4 := unpackMachine4 16693471557
noncomputable def c4752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cfff3fbc3e03f83fe0f340f10fc4cfc00c03f03ff03f2
noncomputable def c4752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4752t⟩
theorem c4752t_closed : every (GhostNGram.checkLocal c4752M c4752S 1) c4752t.values = true := by
  decide +kernel
noncomputable def c4752 : VerifiedNonhalting4 := ⟨c4752M,
  GhostNGram.check_neverHalts c4752M c4752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4752t_closed)⟩
noncomputable def c4753M : Machine 4 := unpackMachine4 16693479557
noncomputable def c4753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f10f343fc00c00fc33f0ffc
noncomputable def c4753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcffef0f8cfef3fbffe
noncomputable def c4753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4753tl c4753tr
noncomputable def c4753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4753t⟩
theorem c4753tl_closed : every (GhostNGram.checkLocal c4753M c4753S 1) c4753tl.values = true := by
  decide +kernel
theorem c4753tr_closed : every (GhostNGram.checkLocal c4753M c4753S 1) c4753tr.values = true := by
  decide +kernel
theorem c4753t_closed : every (GhostNGram.checkLocal c4753M c4753S 1) c4753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4753tl c4753tr (by decide +kernel) c4753tl_closed c4753tr_closed
noncomputable def c4753 : VerifiedNonhalting4 := ⟨c4753M,
  GhostNGram.check_neverHalts c4753M c4753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4753t_closed)⟩
noncomputable def c4754M : Machine 4 := unpackMachine4 16693495557
noncomputable def c4754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfef0fbf3efff80f10f34cfc00c03303ff03f2
noncomputable def c4754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4754t⟩
theorem c4754t_closed : every (GhostNGram.checkLocal c4754M c4754S 1) c4754t.values = true := by
  decide +kernel
noncomputable def c4754 : VerifiedNonhalting4 := ⟨c4754M,
  GhostNGram.check_neverHalts c4754M c4754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4754t_closed)⟩
noncomputable def c4755M : Machine 4 := unpackMachine4 16693535557
noncomputable def c4755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c403033f03fd
noncomputable def c4755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4755t⟩
theorem c4755t_closed : every (GhostNGram.checkLocal c4755M c4755S 1) c4755t.values = true := by
  decide +kernel
noncomputable def c4755 : VerifiedNonhalting4 := ⟨c4755M,
  GhostNGram.check_neverHalts c4755M c4755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4755t_closed)⟩
noncomputable def c4756M : Machine 4 := unpackMachine4 16693543557
noncomputable def c4756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7c3103c43f10ff0ffc00c0cfcf3f3ffc
noncomputable def c4756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffcfefff8cff0fcbc3e0ff4ffdfff4cfe
noncomputable def c4756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4756tl c4756tr
noncomputable def c4756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4756t⟩
theorem c4756tl_closed : every (GhostNGram.checkLocal c4756M c4756S 1) c4756tl.values = true := by
  decide +kernel
theorem c4756tr_closed : every (GhostNGram.checkLocal c4756M c4756S 1) c4756tr.values = true := by
  decide +kernel
theorem c4756t_closed : every (GhostNGram.checkLocal c4756M c4756S 1) c4756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4756tl c4756tr (by decide +kernel) c4756tl_closed c4756tr_closed
noncomputable def c4756 : VerifiedNonhalting4 := ⟨c4756M,
  GhostNGram.check_neverHalts c4756M c4756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4756t_closed)⟩
noncomputable def c4757M : Machine 4 := unpackMachine4 16693551557
noncomputable def c4757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cfff3fbc3e33f8ffe0ff40f10fc43fc00c0cfc3ff03f2
noncomputable def c4757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4757t⟩
theorem c4757t_closed : every (GhostNGram.checkLocal c4757M c4757S 1) c4757t.values = true := by
  decide +kernel
noncomputable def c4757 : VerifiedNonhalting4 := ⟨c4757M,
  GhostNGram.check_neverHalts c4757M c4757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4757t_closed)⟩
noncomputable def c4758M : Machine 4 := unpackMachine4 16693559557
noncomputable def c4758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c403033f03fd
noncomputable def c4758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4758t⟩
theorem c4758t_closed : every (GhostNGram.checkLocal c4758M c4758S 1) c4758t.values = true := by
  decide +kernel
noncomputable def c4758 : VerifiedNonhalting4 := ⟨c4758M,
  GhostNGram.check_neverHalts c4758M c4758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4758t_closed)⟩
noncomputable def c4759M : Machine 4 := unpackMachine4 16693575557
noncomputable def c4759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfe0fcbc3efff80f10fc4cfc00c03f03ff03fd
noncomputable def c4759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4759t⟩
theorem c4759t_closed : every (GhostNGram.checkLocal c4759M c4759S 1) c4759t.values = true := by
  decide +kernel
noncomputable def c4759 : VerifiedNonhalting4 := ⟨c4759M,
  GhostNGram.check_neverHalts c4759M c4759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4759t_closed)⟩
noncomputable def c4760M : Machine 4 := unpackMachine4 16693583557
noncomputable def c4760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff0fbcfefff83f10ff4ffc00c0cfc03c43f2
noncomputable def c4760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4760t⟩
theorem c4760t_closed : every (GhostNGram.checkLocal c4760M c4760S 1) c4760t.values = true := by
  decide +kernel
noncomputable def c4760 : VerifiedNonhalting4 := ⟨c4760M,
  GhostNGram.check_neverHalts c4760M c4760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4760t_closed)⟩
noncomputable def c4761M : Machine 4 := unpackMachine4 16693591557
noncomputable def c4761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffc3ef3fbffe03c43fd00c0cfc3ff03f2
noncomputable def c4761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4761t⟩
theorem c4761t_closed : every (GhostNGram.checkLocal c4761M c4761S 1) c4761t.values = true := by
  decide +kernel
noncomputable def c4761 : VerifiedNonhalting4 := ⟨c4761M,
  GhostNGram.check_neverHalts c4761M c4761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4761t_closed)⟩
noncomputable def c4762M : Machine 4 := unpackMachine4 16693447577
noncomputable def c4762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3fef0fbcfefff80f10fc4cfc00c03f03ff03f2
noncomputable def c4762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4762t⟩
theorem c4762t_closed : every (GhostNGram.checkLocal c4762M c4762S 1) c4762t.values = true := by
  decide +kernel
noncomputable def c4762 : VerifiedNonhalting4 := ⟨c4762M,
  GhostNGram.check_neverHalts c4762M c4762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4762t_closed)⟩
noncomputable def c4763M : Machine 4 := unpackMachine4 16757447597
noncomputable def c4763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffef3f8ffe0f0fc3e03c43f20ff003003f0cfc3ff0cfe
noncomputable def c4763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4763t⟩
theorem c4763t_closed : every (GhostNGram.checkLocal c4763M c4763S 1) c4763t.values = true := by
  decide +kernel
noncomputable def c4763 : VerifiedNonhalting4 := ⟨c4763M,
  GhostNGram.check_neverHalts c4763M c4763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4763t_closed)⟩
noncomputable def c4764M : Machine 4 := unpackMachine4 16885447597
noncomputable def c4764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e03c43f10fc83fc00c03f033f0ffc
noncomputable def c4764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0f0ccff0ffcffe33fbcfe0ffbffe
noncomputable def c4764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c4764tl c4764tr
noncomputable def c4764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4764t⟩
theorem c4764tl_closed : every (GhostNGram.checkLocal c4764M c4764S 1) c4764tl.values = true := by
  decide +kernel
theorem c4764tr_closed : every (GhostNGram.checkLocal c4764M c4764S 1) c4764tr.values = true := by
  decide +kernel
theorem c4764t_closed : every (GhostNGram.checkLocal c4764M c4764S 1) c4764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c4764tl c4764tr (by decide +kernel) c4764tl_closed c4764tr_closed
noncomputable def c4764 : VerifiedNonhalting4 := ⟨c4764M,
  GhostNGram.check_neverHalts c4764M c4764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4764t_closed)⟩
noncomputable def c4765M : Machine 4 := unpackMachine4 17077447597
noncomputable def c4765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f80f10fc83fc00c033033f0ffc
noncomputable def c4765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe33fbcfe3ff83c3
noncomputable def c4765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c4765tl c4765tr
noncomputable def c4765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4765t⟩
theorem c4765tl_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765tl.values = true := by
  decide +kernel
theorem c4765tr_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765tr.values = true := by
  decide +kernel
theorem c4765t_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c4765tl c4765tr (by decide +kernel) c4765tl_closed c4765tr_closed
noncomputable def c4765 : VerifiedNonhalting4 := ⟨c4765M,
  GhostNGram.check_neverHalts c4765M c4765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4765t_closed)⟩
noncomputable def c4766M : Machine 4 := unpackMachine4 17141447597
noncomputable def c4766tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff0f3fcfcff00ffcfc3f003fc000c030fc3c3f033fc
noncomputable def c4766tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03e3cfc8fff23c0f80cf2ffff00f31003c403f2
noncomputable def c4766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c4766tll c4766tlr
noncomputable def c4766trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcfffeffff80fc33cffbf3fe3c3fbf0fe0cff83ffe
noncomputable def c4766trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff03ffc3fff3fffcf3fffc3fc03ff0cffff3ff
noncomputable def c4766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c4766trl c4766trr
noncomputable def c4766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c4766tl c4766tr
noncomputable def c4766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c4766t⟩
theorem c4766tll_closed : every (GhostNGram.checkLocal c4766M c4766S 2) c4766tll.values = true := by
  decide +kernel
theorem c4766tlr_closed : every (GhostNGram.checkLocal c4766M c4766S 2) c4766tlr.values = true := by
  decide +kernel
theorem c4766tl_closed : every (GhostNGram.checkLocal c4766M c4766S 2) c4766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c4766tll c4766tlr (by decide +kernel) c4766tll_closed c4766tlr_closed
theorem c4766trl_closed : every (GhostNGram.checkLocal c4766M c4766S 2) c4766trl.values = true := by
  decide +kernel
theorem c4766trr_closed : every (GhostNGram.checkLocal c4766M c4766S 2) c4766trr.values = true := by
  decide +kernel
theorem c4766tr_closed : every (GhostNGram.checkLocal c4766M c4766S 2) c4766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c4766trl c4766trr (by decide +kernel) c4766trl_closed c4766trr_closed
theorem c4766t_closed : every (GhostNGram.checkLocal c4766M c4766S 2) c4766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c4766tl c4766tr (by decide +kernel) c4766tl_closed c4766tr_closed
noncomputable def c4766 : VerifiedNonhalting4 := ⟨c4766M,
  GhostNGram.check_neverHalts c4766M c4766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4766t_closed)⟩
noncomputable def c4767M : Machine 4 := unpackMachine4 17205447597
noncomputable def c4767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cf83f10cc83f20ff0ffc00c00f033f00f1
noncomputable def c4767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcfc333fc3fffff8cc333fbcfe3ff83c3
noncomputable def c4767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c4767tl c4767tr
noncomputable def c4767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4767t⟩
theorem c4767tl_closed : every (GhostNGram.checkLocal c4767M c4767S 1) c4767tl.values = true := by
  decide +kernel
theorem c4767tr_closed : every (GhostNGram.checkLocal c4767M c4767S 1) c4767tr.values = true := by
  decide +kernel
theorem c4767t_closed : every (GhostNGram.checkLocal c4767M c4767S 1) c4767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c4767tl c4767tr (by decide +kernel) c4767tl_closed c4767tr_closed
noncomputable def c4767 : VerifiedNonhalting4 := ⟨c4767M,
  GhostNGram.check_neverHalts c4767M c4767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4767t_closed)⟩
noncomputable def c4768M : Machine 4 := unpackMachine4 17397447597
noncomputable def c4768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fffffbcfe3ff83f3f0f80f10fc83fc00c0cfc3ff0cfe
noncomputable def c4768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4768t⟩
theorem c4768t_closed : every (GhostNGram.checkLocal c4768M c4768S 1) c4768t.values = true := by
  decide +kernel
noncomputable def c4768 : VerifiedNonhalting4 := ⟨c4768M,
  GhostNGram.check_neverHalts c4768M c4768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4768t_closed)⟩
noncomputable def c4769M : Machine 4 := unpackMachine4 17717447597
noncomputable def c4769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f10fc43fc00c03f033f0ffc
noncomputable def c4769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe33fbcfe3ff83f3
noncomputable def c4769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4769tl c4769tr
noncomputable def c4769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4769t⟩
theorem c4769tl_closed : every (GhostNGram.checkLocal c4769M c4769S 1) c4769tl.values = true := by
  decide +kernel
theorem c4769tr_closed : every (GhostNGram.checkLocal c4769M c4769S 1) c4769tr.values = true := by
  decide +kernel
theorem c4769t_closed : every (GhostNGram.checkLocal c4769M c4769S 1) c4769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4769tl c4769tr (by decide +kernel) c4769tl_closed c4769tr_closed
noncomputable def c4769 : VerifiedNonhalting4 := ⟨c4769M,
  GhostNGram.check_neverHalts c4769M c4769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4769t_closed)⟩
noncomputable def c4770M : Machine 4 := unpackMachine4 17781447597
noncomputable def c4770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffef3f8ffe0fcfc3e0fc43f23ff003033f03fc03c4cfe
noncomputable def c4770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4770t⟩
theorem c4770t_closed : every (GhostNGram.checkLocal c4770M c4770S 1) c4770t.values = true := by
  decide +kernel
noncomputable def c4770 : VerifiedNonhalting4 := ⟨c4770M,
  GhostNGram.check_neverHalts c4770M c4770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4770t_closed)⟩
noncomputable def c4771M : Machine 4 := unpackMachine4 17845447597
noncomputable def c4771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fffffbcfe3ff83f3f0f80f10fc83fc00c0cfc3ff0cfe
noncomputable def c4771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4771t⟩
theorem c4771t_closed : every (GhostNGram.checkLocal c4771M c4771S 1) c4771t.values = true := by
  decide +kernel
noncomputable def c4771 : VerifiedNonhalting4 := ⟨c4771M,
  GhostNGram.check_neverHalts c4771M c4771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4771t_closed)⟩
noncomputable def c4772M : Machine 4 := unpackMachine4 16696655237
noncomputable def c4772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffff2cfc8ff2f0f8ccdf3340f100c300cc3c43f2
noncomputable def c4772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4772t⟩
theorem c4772t_closed : every (GhostNGram.checkLocal c4772M c4772S 1) c4772t.values = true := by
  decide +kernel
noncomputable def c4772 : VerifiedNonhalting4 := ⟨c4772M,
  GhostNGram.check_neverHalts c4772M c4772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4772t_closed)⟩
noncomputable def c4773M : Machine 4 := unpackMachine4 16696655337
noncomputable def c4773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcccd0fcbc3ec0300f100c0c3000300cd
noncomputable def c4773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4773t⟩
theorem c4773t_closed : every (GhostNGram.checkLocal c4773M c4773S 1) c4773t.values = true := by
  decide +kernel
noncomputable def c4773 : VerifiedNonhalting4 := ⟨c4773M,
  GhostNGram.check_neverHalts c4773M c4773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4773t_closed)⟩
noncomputable def c4774M : Machine 4 := unpackMachine4 16696655357
noncomputable def c4774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c4f3103c70cc00c300ccc333cc
noncomputable def c4774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3fbffe33fff3e3f343f2f0f80fe
noncomputable def c4774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4774tl c4774tr
noncomputable def c4774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4774t⟩
theorem c4774tl_closed : every (GhostNGram.checkLocal c4774M c4774S 1) c4774tl.values = true := by
  decide +kernel
theorem c4774tr_closed : every (GhostNGram.checkLocal c4774M c4774S 1) c4774tr.values = true := by
  decide +kernel
theorem c4774t_closed : every (GhostNGram.checkLocal c4774M c4774S 1) c4774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4774tl c4774tr (by decide +kernel) c4774tl_closed c4774tr_closed
noncomputable def c4774 : VerifiedNonhalting4 := ⟨c4774M,
  GhostNGram.check_neverHalts c4774M c4774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4774t_closed)⟩
noncomputable def c4775M : Machine 4 := unpackMachine4 16696655437
noncomputable def c4775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703c00c0c3000f00f1
noncomputable def c4775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3e33fcff2f3343f2cfcbff2
noncomputable def c4775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4775tl c4775tr
noncomputable def c4775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4775t⟩
theorem c4775tl_closed : every (GhostNGram.checkLocal c4775M c4775S 1) c4775tl.values = true := by
  decide +kernel
theorem c4775tr_closed : every (GhostNGram.checkLocal c4775M c4775S 1) c4775tr.values = true := by
  decide +kernel
theorem c4775t_closed : every (GhostNGram.checkLocal c4775M c4775S 1) c4775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4775tl c4775tr (by decide +kernel) c4775tl_closed c4775tr_closed
noncomputable def c4775 : VerifiedNonhalting4 := ⟨c4775M,
  GhostNGram.check_neverHalts c4775M c4775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4775t_closed)⟩
noncomputable def c4776M : Machine 4 := unpackMachine4 16696655457
noncomputable def c4776tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff33fc30c40fc00c3030c0f30fc
noncomputable def c4776tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdffc4c0d33373f133c7cf10fc4ff1
noncomputable def c4776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c4776tll c4776tlr
noncomputable def c4776trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe3fcbff2f0f83f2cf34fcdff373f2
noncomputable def c4776trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcffef3f83fecffbffe
noncomputable def c4776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c4776trl c4776trr
noncomputable def c4776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4776tl c4776tr
noncomputable def c4776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4776t⟩
theorem c4776tll_closed : every (GhostNGram.checkLocal c4776M c4776S 1) c4776tll.values = true := by
  decide +kernel
theorem c4776tlr_closed : every (GhostNGram.checkLocal c4776M c4776S 1) c4776tlr.values = true := by
  decide +kernel
theorem c4776tl_closed : every (GhostNGram.checkLocal c4776M c4776S 1) c4776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c4776tll c4776tlr (by decide +kernel) c4776tll_closed c4776tlr_closed
theorem c4776trl_closed : every (GhostNGram.checkLocal c4776M c4776S 1) c4776trl.values = true := by
  decide +kernel
theorem c4776trr_closed : every (GhostNGram.checkLocal c4776M c4776S 1) c4776trr.values = true := by
  decide +kernel
theorem c4776tr_closed : every (GhostNGram.checkLocal c4776M c4776S 1) c4776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c4776trl c4776trr (by decide +kernel) c4776trl_closed c4776trr_closed
theorem c4776t_closed : every (GhostNGram.checkLocal c4776M c4776S 1) c4776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4776tl c4776tr (by decide +kernel) c4776tl_closed c4776tr_closed
noncomputable def c4776 : VerifiedNonhalting4 := ⟨c4776M,
  GhostNGram.check_neverHalts c4776M c4776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4776t_closed)⟩
noncomputable def c4777M : Machine 4 := unpackMachine4 16696655537
noncomputable def c4777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c70fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c4777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3fbffe33fc3f233343cd3f37c3e
noncomputable def c4777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4777tl c4777tr
noncomputable def c4777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4777t⟩
theorem c4777tl_closed : every (GhostNGram.checkLocal c4777M c4777S 1) c4777tl.values = true := by
  decide +kernel
theorem c4777tr_closed : every (GhostNGram.checkLocal c4777M c4777S 1) c4777tr.values = true := by
  decide +kernel
theorem c4777t_closed : every (GhostNGram.checkLocal c4777M c4777S 1) c4777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4777tl c4777tr (by decide +kernel) c4777tl_closed c4777tr_closed
noncomputable def c4777 : VerifiedNonhalting4 := ⟨c4777M,
  GhostNGram.check_neverHalts c4777M c4777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4777t_closed)⟩
noncomputable def c4778M : Machine 4 := unpackMachine4 16696655557
noncomputable def c4778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc4cf10fc73fc00c303cc3f00f1
noncomputable def c4778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffcfe3f343f2f0f83fe
noncomputable def c4778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4778tl c4778tr
noncomputable def c4778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4778t⟩
theorem c4778tl_closed : every (GhostNGram.checkLocal c4778M c4778S 1) c4778tl.values = true := by
  decide +kernel
theorem c4778tr_closed : every (GhostNGram.checkLocal c4778M c4778S 1) c4778tr.values = true := by
  decide +kernel
theorem c4778t_closed : every (GhostNGram.checkLocal c4778M c4778S 1) c4778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4778tl c4778tr (by decide +kernel) c4778tl_closed c4778tr_closed
noncomputable def c4778 : VerifiedNonhalting4 := ⟨c4778M,
  GhostNGram.check_neverHalts c4778M c4778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4778t_closed)⟩
noncomputable def c4779M : Machine 4 := unpackMachine4 16760663217
noncomputable def c4779tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f100c303000c4cf1
noncomputable def c4779tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3343cdcf370cd003700d0334ccd
noncomputable def c4779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4779tll c4779tlr
noncomputable def c4779trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe3fcbff2f0f83f2f0c80f2c3cb3f2
noncomputable def c4779trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc03cff8ffefff8c3f
noncomputable def c4779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c4779trl c4779trr
noncomputable def c4779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c4779tl c4779tr
noncomputable def c4779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4779t⟩
theorem c4779tll_closed : every (GhostNGram.checkLocal c4779M c4779S 1) c4779tll.values = true := by
  decide +kernel
theorem c4779tlr_closed : every (GhostNGram.checkLocal c4779M c4779S 1) c4779tlr.values = true := by
  decide +kernel
theorem c4779tl_closed : every (GhostNGram.checkLocal c4779M c4779S 1) c4779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4779tll c4779tlr (by decide +kernel) c4779tll_closed c4779tlr_closed
theorem c4779trl_closed : every (GhostNGram.checkLocal c4779M c4779S 1) c4779trl.values = true := by
  decide +kernel
theorem c4779trr_closed : every (GhostNGram.checkLocal c4779M c4779S 1) c4779trr.values = true := by
  decide +kernel
theorem c4779tr_closed : every (GhostNGram.checkLocal c4779M c4779S 1) c4779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c4779trl c4779trr (by decide +kernel) c4779trl_closed c4779trr_closed
theorem c4779t_closed : every (GhostNGram.checkLocal c4779M c4779S 1) c4779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c4779tl c4779tr (by decide +kernel) c4779tl_closed c4779tr_closed
noncomputable def c4779 : VerifiedNonhalting4 := ⟨c4779M,
  GhostNGram.check_neverHalts c4779M c4779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4779t_closed)⟩
noncomputable def c4780M : Machine 4 := unpackMachine4 17400663217
noncomputable def c4780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf337c3203c70f100c3c3000c700d
noncomputable def c4780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0ccc3f33ffff20fcb3f23fcbc3e
noncomputable def c4780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4780tl c4780tr
noncomputable def c4780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4780t⟩
theorem c4780tl_closed : every (GhostNGram.checkLocal c4780M c4780S 1) c4780tl.values = true := by
  decide +kernel
theorem c4780tr_closed : every (GhostNGram.checkLocal c4780M c4780S 1) c4780tr.values = true := by
  decide +kernel
theorem c4780t_closed : every (GhostNGram.checkLocal c4780M c4780S 1) c4780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4780tl c4780tr (by decide +kernel) c4780tl_closed c4780tr_closed
noncomputable def c4780 : VerifiedNonhalting4 := ⟨c4780M,
  GhostNGram.check_neverHalts c4780M c4780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4780t_closed)⟩
noncomputable def c4781M : Machine 4 := unpackMachine4 16696671217
noncomputable def c4781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8ccd3f343f100c00f133c4ff1
noncomputable def c4781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33fc3fef0fb0fef3fb3fe
noncomputable def c4781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4781tl c4781tr
noncomputable def c4781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4781t⟩
theorem c4781tl_closed : every (GhostNGram.checkLocal c4781M c4781S 1) c4781tl.values = true := by
  decide +kernel
theorem c4781tr_closed : every (GhostNGram.checkLocal c4781M c4781S 1) c4781tr.values = true := by
  decide +kernel
theorem c4781t_closed : every (GhostNGram.checkLocal c4781M c4781S 1) c4781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4781tl c4781tr (by decide +kernel) c4781tl_closed c4781tr_closed
noncomputable def c4781 : VerifiedNonhalting4 := ⟨c4781M,
  GhostNGram.check_neverHalts c4781M c4781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4781t_closed)⟩
noncomputable def c4782M : Machine 4 := unpackMachine4 16760679217
noncomputable def c4782tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c3c4cf100c303003c7cf1
noncomputable def c4782tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcbfcd30c83f20f373cdc334ccdf334fcd
noncomputable def c4782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4782tll c4782tlr
noncomputable def c4782trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f3fe3ffbffe33fbcfeffc8c3ef0f83fe
noncomputable def c4782trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffc0fc0ffc3ffcff
noncomputable def c4782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c4782trl c4782trr
noncomputable def c4782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4782tl c4782tr
noncomputable def c4782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4782t⟩
theorem c4782tll_closed : every (GhostNGram.checkLocal c4782M c4782S 1) c4782tll.values = true := by
  decide +kernel
theorem c4782tlr_closed : every (GhostNGram.checkLocal c4782M c4782S 1) c4782tlr.values = true := by
  decide +kernel
theorem c4782tl_closed : every (GhostNGram.checkLocal c4782M c4782S 1) c4782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4782tll c4782tlr (by decide +kernel) c4782tll_closed c4782tlr_closed
theorem c4782trl_closed : every (GhostNGram.checkLocal c4782M c4782S 1) c4782trl.values = true := by
  decide +kernel
theorem c4782trr_closed : every (GhostNGram.checkLocal c4782M c4782S 1) c4782trr.values = true := by
  decide +kernel
theorem c4782tr_closed : every (GhostNGram.checkLocal c4782M c4782S 1) c4782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c4782trl c4782trr (by decide +kernel) c4782trl_closed c4782trr_closed
theorem c4782t_closed : every (GhostNGram.checkLocal c4782M c4782S 1) c4782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4782tl c4782tr (by decide +kernel) c4782tl_closed c4782tr_closed
noncomputable def c4782 : VerifiedNonhalting4 := ⟨c4782M,
  GhostNGram.check_neverHalts c4782M c4782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4782t_closed)⟩
noncomputable def c4783M : Machine 4 := unpackMachine4 17400679217
noncomputable def c4783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff03f33ffc3e3fcbff2f0cc3f2f334c32c3c4030f0c00f133373f2
noncomputable def c4783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4783t⟩
theorem c4783t_closed : every (GhostNGram.checkLocal c4783M c4783S 1) c4783t.values = true := by
  decide +kernel
noncomputable def c4783 : VerifiedNonhalting4 := ⟨c4783M,
  GhostNGram.check_neverHalts c4783M c4783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4783t_closed)⟩
noncomputable def c4784M : Machine 4 := unpackMachine4 16696695237
noncomputable def c4784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3f83f2f0fbffe33340f10fc43f000c00f00c30fcd
noncomputable def c4784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4784t⟩
theorem c4784t_closed : every (GhostNGram.checkLocal c4784M c4784S 1) c4784t.values = true := by
  decide +kernel
noncomputable def c4784 : VerifiedNonhalting4 := ⟨c4784M,
  GhostNGram.check_neverHalts c4784M c4784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4784t_closed)⟩
noncomputable def c4785M : Machine 4 := unpackMachine4 16696695257
noncomputable def c4785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c40300c30ccd
noncomputable def c4785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4785t⟩
theorem c4785t_closed : every (GhostNGram.checkLocal c4785M c4785S 1) c4785t.values = true := by
  decide +kernel
noncomputable def c4785 : VerifiedNonhalting4 := ⟨c4785M,
  GhostNGram.check_neverHalts c4785M c4785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4785t_closed)⟩
noncomputable def c4786M : Machine 4 := unpackMachine4 16696695337
noncomputable def c4786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3efcf8ccd00c030c03c43f2
noncomputable def c4786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4786t⟩
theorem c4786t_closed : every (GhostNGram.checkLocal c4786M c4786S 1) c4786t.values = true := by
  decide +kernel
noncomputable def c4786 : VerifiedNonhalting4 := ⟨c4786M,
  GhostNGram.check_neverHalts c4786M c4786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4786t_closed)⟩
noncomputable def c4787M : Machine 4 := unpackMachine4 16696695437
noncomputable def c4787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffffe33fff3e0fcbc3ef3f83cd03c4ccd3fc00300cc0cf00cf0fcd
noncomputable def c4787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4787t⟩
theorem c4787t_closed : every (GhostNGram.checkLocal c4787M c4787S 1) c4787t.values = true := by
  decide +kernel
noncomputable def c4787 : VerifiedNonhalting4 := ⟨c4787M,
  GhostNGram.check_neverHalts c4787M c4787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4787t_closed)⟩
noncomputable def c4788M : Machine 4 := unpackMachine4 16696695457
noncomputable def c4788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cfff3f83f2f0f83fe33343f13fc40f100c033c33c4fcd
noncomputable def c4788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4788t⟩
theorem c4788t_closed : every (GhostNGram.checkLocal c4788M c4788S 1) c4788t.values = true := by
  decide +kernel
noncomputable def c4788 : VerifiedNonhalting4 := ⟨c4788M,
  GhostNGram.check_neverHalts c4788M c4788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4788t_closed)⟩
noncomputable def c4789M : Machine 4 := unpackMachine4 16696695537
noncomputable def c4789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3fbc3efcfbffe3f343f1333433c00c00f003c43f2
noncomputable def c4789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4789t⟩
theorem c4789t_closed : every (GhostNGram.checkLocal c4789M c4789S 1) c4789t.values = true := by
  decide +kernel
noncomputable def c4789 : VerifiedNonhalting4 := ⟨c4789M,
  GhostNGram.check_neverHalts c4789M c4789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4789t_closed)⟩
noncomputable def c4790M : Machine 4 := unpackMachine4 16696695557
noncomputable def c4790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3efcf8ccd00c033c03c43f2
noncomputable def c4790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4790t⟩
theorem c4790t_closed : every (GhostNGram.checkLocal c4790M c4790S 1) c4790t.values = true := by
  decide +kernel
noncomputable def c4790 : VerifiedNonhalting4 := ⟨c4790M,
  GhostNGram.check_neverHalts c4790M c4790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4790t_closed)⟩
noncomputable def c4791M : Machine 4 := unpackMachine4 16696711217
noncomputable def c4791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc33efcf83f200c00f13337c3e
noncomputable def c4791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4791t⟩
theorem c4791t_closed : every (GhostNGram.checkLocal c4791M c4791S 1) c4791t.values = true := by
  decide +kernel
noncomputable def c4791 : VerifiedNonhalting4 := ⟨c4791M,
  GhostNGram.check_neverHalts c4791M c4791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4791t_closed)⟩
noncomputable def c4792M : Machine 4 := unpackMachine4 16760719217
noncomputable def c4792tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c43f000c303003c00f1
noncomputable def c4792tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3cbfcdf3343cd3f37c32
noncomputable def c4792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4792tll c4792tlr
noncomputable def c4792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33fc303fffbc030ffbff2f0fbcfe3ffbc3f
noncomputable def c4792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4792tl c4792tr
noncomputable def c4792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4792t⟩
theorem c4792tll_closed : every (GhostNGram.checkLocal c4792M c4792S 1) c4792tll.values = true := by
  decide +kernel
theorem c4792tlr_closed : every (GhostNGram.checkLocal c4792M c4792S 1) c4792tlr.values = true := by
  decide +kernel
theorem c4792tl_closed : every (GhostNGram.checkLocal c4792M c4792S 1) c4792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4792tll c4792tlr (by decide +kernel) c4792tll_closed c4792tlr_closed
theorem c4792tr_closed : every (GhostNGram.checkLocal c4792M c4792S 1) c4792tr.values = true := by
  decide +kernel
theorem c4792t_closed : every (GhostNGram.checkLocal c4792M c4792S 1) c4792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4792tl c4792tr (by decide +kernel) c4792tl_closed c4792tr_closed
noncomputable def c4792 : VerifiedNonhalting4 := ⟨c4792M,
  GhostNGram.check_neverHalts c4792M c4792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4792t_closed)⟩
noncomputable def c4793M : Machine 4 := unpackMachine4 17400719217
noncomputable def c4793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcf3ffcffc3ff0fbc330cffcf2f0c8cf23334030f0c00f1f3343f2
noncomputable def c4793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4793t⟩
theorem c4793t_closed : every (GhostNGram.checkLocal c4793M c4793S 1) c4793t.values = true := by
  decide +kernel
noncomputable def c4793 : VerifiedNonhalting4 := ⟨c4793M,
  GhostNGram.check_neverHalts c4793M c4793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4793t_closed)⟩
noncomputable def c4794M : Machine 4 := unpackMachine4 16696735237
noncomputable def c4794tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330cc3333cccc033c0c00c303000300cc
noncomputable def c4794tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70f13f33fcc03c4cf1
noncomputable def c4794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c4794tll c4794tlr
noncomputable def c4794trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2cff4ffd33f7cfd0ff7ffd
noncomputable def c4794trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcffef3f83fecffbffe
noncomputable def c4794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4794trl c4794trr
noncomputable def c4794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4794tl c4794tr
noncomputable def c4794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4794t⟩
theorem c4794tll_closed : every (GhostNGram.checkLocal c4794M c4794S 1) c4794tll.values = true := by
  decide +kernel
theorem c4794tlr_closed : every (GhostNGram.checkLocal c4794M c4794S 1) c4794tlr.values = true := by
  decide +kernel
theorem c4794tl_closed : every (GhostNGram.checkLocal c4794M c4794S 1) c4794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c4794tll c4794tlr (by decide +kernel) c4794tll_closed c4794tlr_closed
theorem c4794trl_closed : every (GhostNGram.checkLocal c4794M c4794S 1) c4794trl.values = true := by
  decide +kernel
theorem c4794trr_closed : every (GhostNGram.checkLocal c4794M c4794S 1) c4794trr.values = true := by
  decide +kernel
theorem c4794tr_closed : every (GhostNGram.checkLocal c4794M c4794S 1) c4794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4794trl c4794trr (by decide +kernel) c4794trl_closed c4794trr_closed
theorem c4794t_closed : every (GhostNGram.checkLocal c4794M c4794S 1) c4794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4794tl c4794tr (by decide +kernel) c4794tl_closed c4794tr_closed
noncomputable def c4794 : VerifiedNonhalting4 := ⟨c4794M,
  GhostNGram.check_neverHalts c4794M c4794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4794t_closed)⟩
noncomputable def c4795M : Machine 4 := unpackMachine4 16696735337
noncomputable def c4795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33f43f2f0fbc0c00c000c30300f1
noncomputable def c4795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4795t⟩
theorem c4795t_closed : every (GhostNGram.checkLocal c4795M c4795S 1) c4795t.values = true := by
  decide +kernel
noncomputable def c4795 : VerifiedNonhalting4 := ⟨c4795M,
  GhostNGram.check_neverHalts c4795M c4795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4795t_closed)⟩
noncomputable def c4796M : Machine 4 := unpackMachine4 16696735357
noncomputable def c4796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33f43f2f0f80f100c3c30f030c3d
noncomputable def c4796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4796t⟩
theorem c4796t_closed : every (GhostNGram.checkLocal c4796M c4796S 1) c4796t.values = true := by
  decide +kernel
noncomputable def c4796 : VerifiedNonhalting4 := ⟨c4796M,
  GhostNGram.check_neverHalts c4796M c4796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4796t_closed)⟩
noncomputable def c4797M : Machine 4 := unpackMachine4 16696735377
noncomputable def c4797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33fc3f200f8c3e03c40fd00c0c0cf030cfd
noncomputable def c4797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4797t⟩
theorem c4797t_closed : every (GhostNGram.checkLocal c4797M c4797S 1) c4797t.values = true := by
  decide +kernel
noncomputable def c4797 : VerifiedNonhalting4 := ⟨c4797M,
  GhostNGram.check_neverHalts c4797M c4797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4797t_closed)⟩
noncomputable def c4798M : Machine 4 := unpackMachine4 16696735437
noncomputable def c4798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff3f43f2f0f80f100c3c30f0f0cfd
noncomputable def c4798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4798t⟩
theorem c4798t_closed : every (GhostNGram.checkLocal c4798M c4798S 1) c4798t.values = true := by
  decide +kernel
noncomputable def c4798 : VerifiedNonhalting4 := ⟨c4798M,
  GhostNGram.check_neverHalts c4798M c4798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4798t_closed)⟩
noncomputable def c4799M : Machine 4 := unpackMachine4 16696735457
noncomputable def c4799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c4799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccfef3f83f20ff4ffdfff7c3e
noncomputable def c4799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4799tl c4799tr
noncomputable def c4799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4799t⟩
theorem c4799tl_closed : every (GhostNGram.checkLocal c4799M c4799S 1) c4799tl.values = true := by
  decide +kernel
theorem c4799tr_closed : every (GhostNGram.checkLocal c4799M c4799S 1) c4799tr.values = true := by
  decide +kernel
theorem c4799t_closed : every (GhostNGram.checkLocal c4799M c4799S 1) c4799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4799tl c4799tr (by decide +kernel) c4799tl_closed c4799tr_closed
noncomputable def c4799 : VerifiedNonhalting4 := ⟨c4799M,
  GhostNGram.check_neverHalts c4799M c4799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4799t_closed)⟩
noncomputable def c4800M : Machine 4 := unpackMachine4 16696735537
noncomputable def c4800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c4800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffc3e33f4ffd0fcbcfe
noncomputable def c4800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4800tl c4800tr
noncomputable def c4800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4800t⟩
theorem c4800tl_closed : every (GhostNGram.checkLocal c4800M c4800S 1) c4800tl.values = true := by
  decide +kernel
theorem c4800tr_closed : every (GhostNGram.checkLocal c4800M c4800S 1) c4800tr.values = true := by
  decide +kernel
theorem c4800t_closed : every (GhostNGram.checkLocal c4800M c4800S 1) c4800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4800tl c4800tr (by decide +kernel) c4800tl_closed c4800tr_closed
noncomputable def c4800 : VerifiedNonhalting4 := ⟨c4800M,
  GhostNGram.check_neverHalts c4800M c4800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4800t_closed)⟩
noncomputable def c4801M : Machine 4 := unpackMachine4 16696735557
noncomputable def c4801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c4030f0f0cfd
noncomputable def c4801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4801t⟩
theorem c4801t_closed : every (GhostNGram.checkLocal c4801M c4801S 1) c4801t.values = true := by
  decide +kernel
noncomputable def c4801 : VerifiedNonhalting4 := ⟨c4801M,
  GhostNGram.check_neverHalts c4801M c4801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4801t_closed)⟩
noncomputable def c4802M : Machine 4 := unpackMachine4 16696735577
noncomputable def c4802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40f10fc4cfdf3f0ffc00c3c3c33f3ffc
noncomputable def c4802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ffbffe33ffcfe0fcbc3e33f83fe
noncomputable def c4802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4802tl c4802tr
noncomputable def c4802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4802t⟩
theorem c4802tl_closed : every (GhostNGram.checkLocal c4802M c4802S 1) c4802tl.values = true := by
  decide +kernel
theorem c4802tr_closed : every (GhostNGram.checkLocal c4802M c4802S 1) c4802tr.values = true := by
  decide +kernel
theorem c4802t_closed : every (GhostNGram.checkLocal c4802M c4802S 1) c4802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4802tl c4802tr (by decide +kernel) c4802tl_closed c4802tr_closed
noncomputable def c4802 : VerifiedNonhalting4 := ⟨c4802M,
  GhostNGram.check_neverHalts c4802M c4802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4802t_closed)⟩
noncomputable def c4803M : Machine 4 := unpackMachine4 16696735597
noncomputable def c4803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c4030f0f0cfd
noncomputable def c4803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4803t⟩
theorem c4803t_closed : every (GhostNGram.checkLocal c4803M c4803S 1) c4803t.values = true := by
  decide +kernel
noncomputable def c4803 : VerifiedNonhalting4 := ⟨c4803M,
  GhostNGram.check_neverHalts c4803M c4803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4803t_closed)⟩
noncomputable def c4804M : Machine 4 := unpackMachine4 16696743217
noncomputable def c4804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f8cfff0fbffd0fc8cfe0ff4cfdf3f40f100c3c31f0f4ffd
noncomputable def c4804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4804t⟩
theorem c4804t_closed : every (GhostNGram.checkLocal c4804M c4804S 1) c4804t.values = true := by
  decide +kernel
noncomputable def c4804 : VerifiedNonhalting4 := ⟨c4804M,
  GhostNGram.check_neverHalts c4804M c4804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4804t_closed)⟩
noncomputable def c4805M : Machine 4 := unpackMachine4 16696751217
noncomputable def c4805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0f8cff33f403003c43f2
noncomputable def c4805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4805t⟩
theorem c4805t_closed : every (GhostNGram.checkLocal c4805M c4805S 1) c4805t.values = true := by
  decide +kernel
noncomputable def c4805 : VerifiedNonhalting4 := ⟨c4805M,
  GhostNGram.check_neverHalts c4805M c4805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4805t_closed)⟩
noncomputable def c4806M : Machine 4 := unpackMachine4 16760759217
noncomputable def c4806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7c32f3f43fd3ff7cf10fc40f100c303033c4cfd
noncomputable def c4806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffef0fbcfe0ffbc03
noncomputable def c4806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4806tl c4806tr
noncomputable def c4806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4806t⟩
theorem c4806tl_closed : every (GhostNGram.checkLocal c4806M c4806S 1) c4806tl.values = true := by
  decide +kernel
theorem c4806tr_closed : every (GhostNGram.checkLocal c4806M c4806S 1) c4806tr.values = true := by
  decide +kernel
theorem c4806t_closed : every (GhostNGram.checkLocal c4806M c4806S 1) c4806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4806tl c4806tr (by decide +kernel) c4806tl_closed c4806tr_closed
noncomputable def c4806 : VerifiedNonhalting4 := ⟨c4806M,
  GhostNGram.check_neverHalts c4806M c4806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4806t_closed)⟩
noncomputable def c4807M : Machine 4 := unpackMachine4 17400759217
noncomputable def c4807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fc3f2f0fbc3333f7cfd00c3c3003c7c32
noncomputable def c4807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4807t⟩
theorem c4807t_closed : every (GhostNGram.checkLocal c4807M c4807S 1) c4807t.values = true := by
  decide +kernel
noncomputable def c4807 : VerifiedNonhalting4 := ⟨c4807M,
  GhostNGram.check_neverHalts c4807M c4807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4807t_closed)⟩
noncomputable def c4808M : Machine 4 := unpackMachine4 16696775237
noncomputable def c4808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33f43f2f0f83cc00c000c03300f1
noncomputable def c4808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4808t⟩
theorem c4808t_closed : every (GhostNGram.checkLocal c4808M c4808S 1) c4808t.values = true := by
  decide +kernel
noncomputable def c4808 : VerifiedNonhalting4 := ⟨c4808M,
  GhostNGram.check_neverHalts c4808M c4808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4808t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
