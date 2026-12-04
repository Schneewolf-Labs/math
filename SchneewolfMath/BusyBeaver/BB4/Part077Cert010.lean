import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part077
noncomputable def c753M : Machine 4 := unpackMachine4 11646823207
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cffe0c0c0f230f4f3d33fbcf10cc7f3100c400003003c0f0c7ff1
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 11966823207
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030f3ccfe3cf40f23ffbcf1ffc7c310000031fcc4c3d
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 12606823207
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3ff833303c8c3d3cf4cfef3c4331fcc403100000c0f0c7ff1
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 14142823227
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dc0c7c3130f7ccc000300c3330031
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfec3c8cf2f3cbcfe
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 14142823327
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33f8ffe3cf7ff130f40f2fcc4031f0c4ccc000030c3f33cf1
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 14142823427
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fbc3d03cbcfef0c7cfc00c7c3c0003c0033f0c3d
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 14142823447
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe03c8cfe0fffc3130f7cfc0000cfc00c7c3d
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 14142823467
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbc3130f7cfc0003c3c33f0031
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 14142823487
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3f80f233fbc3f30f4031f0c4cfc0003c00f3f3c3d
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 14142823527
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4031f0c43fc00003c033f0ffc
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff8f3df3c7ff130f40f2
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 14142823547
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40310000cfcf3f3c31
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfe3ff7ffd03cbcfe
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 14142823587
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0f233fbc310000cfc00c4c3d
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 15422823207
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe03c8cfe0fffc3d33f7c31000003130f7cfd
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 16702823207
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff03c8cfef0c400000c4c3d
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 18046823207
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f800f20c3f8f0fe3c0c7f03100003c000000c4303d
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ff00ffc33ff3cffcf0ff3c0fff03f0c3fff0ff
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 2) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 18686823207
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fccfef0f40f2f0c4000f00003130f7cfe
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 20542823207
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83ff03c8c3d3cf4cfef3c4331fcc403100003c0f0c7ff1
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 21822823207
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f43f10000031f0c4c3d
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfefff40f20fcbcfe
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 23102823207
noncomputable def c771tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7a80099b5000e0009654f5980005a5acea00166d4075800048900000000402b35800028100000008a067598000595
noncomputable def c771tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe04b6b14f59b5edabd9d66d7b6af4f5980adabdacea56be6d407abdaf9b5aceaf6be6d675980adabd
noncomputable def c771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32906082741) c771tll c771tlr
noncomputable def c771trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x275995af6d6000e0025ab800395af6d63d6656bdb58f5980056ae00000114e0800025b13820000f6c4e0a75980056ae
noncomputable def c771trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xacead7b5f3eb3a80ad7cf01ead7b5f3c00035ed89f3d66f6bdb5a759bdaf6d6000004b627c07a80ad7cf
noncomputable def c771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1004205782) c771trl c771trr
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996072133) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3daf2b5ed7b409680ad001200140010000), (unpackWindows 6 3 5 0x2b3a80f59d667acc0038000), c771t⟩
theorem c771tll_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tll.values = true := by
  decide +kernel
theorem c771tlr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tlr.values = true := by
  decide +kernel
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32906082741) c771tll c771tlr (by decide +kernel) c771tll_closed c771tlr_closed
theorem c771trl_closed : every (GhostNGram.checkLocal c771M c771S 2) c771trl.values = true := by
  decide +kernel
theorem c771trr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771trr.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1004205782) c771trl c771trr (by decide +kernel) c771trl_closed c771trr_closed
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 2) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996072133) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 24766823207
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3ff33f8f3d03c8ffeffc7f31f3c40310000300f0c4c3d
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 25406823207
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3ff83f303c8c3d3cf4cfef3c4331fcc403100003c0f0c7ff1
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 1093231287
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd30f40f1c3c7c3d30c4031c0c400c0003000c033c31
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf338033c33bc0e0338cce3fc83f2cfc8cf203cb0f2f3cbff2
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 20494831207
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f40310000cc0f303c31
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef338cf2fcf7c3203cbcf2
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 21774831207
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff23c0c800f20cff4fff10c0f43ffd03fc433f13cfc7f0310000000313c3c43ff1
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fffcffff0ffc03ff30ffc0fff303fcffcef00fc0fce0cf38f3ce0ff3bc0ff
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 2) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 85231287
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4031c0c7c31cc30f0c000000c0c33f0c
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30fcce000c0c333cbcf2f0c80f2c3c8cce
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 725231287
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703d00c7031f0c730c3c30c0c0000c000c33f0c
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3333bccec0cf0f233cbc32f0f4c3203cbcf2
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 1301231387
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f1ff3c7f331030c7fc31ffcc43f0c000c40f000000003000cc33f031
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce0303cfcce003c8f0ce3cf38fc323ccc83c3dfffc4303d3c0c8ff32
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 2) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 2581231387
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccf7f33dfc0f7c3310c0f4333d00cc40031fc0c4f30c00000330cfcc30c331
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f03ffc0f0303cf0cefc3383c0f3f3c80cf20f3c8f0f2fc0c800f2fc3cbfcf2
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 2) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 3861231387
noncomputable def c781tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c7f031030c43f0c000000f000cc300031
noncomputable def c781tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc433f1fcfc43cf1ffcc430f1fc3c7fcf1
noncomputable def c781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c781tll c781tlr
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c0fce3ff3803ce3c338fcce3cf38ff323ccc80f323f0c8303d0f0f4f03200cc800f2
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c781t⟩
theorem c781tll_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tll.values = true := by
  decide +kernel
theorem c781tlr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tlr.values = true := by
  decide +kernel
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c781tll c781tlr (by decide +kernel) c781tll_closed c781tlr_closed
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 7701231387
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc7fff1ffcc7f0f1ff3c7f031ff0c43f0c00000330c000c7f331
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffce0303cf0ce3f338f3ce3ccc8ff320f0f4f0323f0c800f2
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 2) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 8981231387
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc7fff1ffcc7f0f1ff3c7f031ff0c43f0c00000330c000c7f331
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffce0303cf0ce3f338f3ce3ccc8ff320f0f4f0323f0c800f2
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 2) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 10261231387
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f1fc3c7fcf1fccc43c31ff0c7ff31fc0c400310c0c4330c0000003000fc300c31
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff380c0f3f33800ce3c338f3ce3fcc8fc323ccc800320c0f43c3d3c0c800f2
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 2) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 15381231387
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c7fcf10fcc43331fccc7ff31030c40031fc0c4330c0000003000fc33fc31
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff380c3f3f338f0ce03338f3ce3fcc8fc323ccc83c3dfffc4303d3c0c800f2
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 2) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 20501231387
noncomputable def c786tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4dd65ac1d70003cdd37343b525ac1d7000380b07340000000040000041d31000001374c400003c1d3734
noncomputable def c786tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4dd7374dd71775c1d375c3b53374dd70ed4c1d375c3b535ac1d71375d6b075c5dd75ac1d71375c1d375c
noncomputable def c786tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612112922460) c786tlll c786tllr
noncomputable def c786tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4dd602d6b053758005ac15dd60016b0400380026953b520000a0400000022810000e988a04003ba62695
noncomputable def c786tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b53583af35375960ebcd5dd6583af35775d6b5ac14dd65ad6b0577596b5ac14dd75ad6b04ed4960ebcd
noncomputable def c786tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612089875137) c786tlrl c786tlrr
noncomputable def c786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612170737500) c786tll c786tlr
noncomputable def c786trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1db074d2280004c4538201da0001229775ba6ebcd5dd7583af34ed4ba6ebcd4dd6e9baf340000045382
noncomputable def c786trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a6e02c16e9a9bd6b582ebaef5ad60b9a9b96b582e01da0016099a9b80b582ebaee02d60baebb96b582e
noncomputable def c786trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31891207306) c786trll c786trlr
noncomputable def c786trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbaeee9ba6beebbd60e9af6a6ee9ba6bc076ba6e9a70000e9ba67c076d60e9a76a6f583a6beebbcdd35babaef074d6e9a9bcdd35babaef5ac16e9a9b96b05babaee5ac16e9a9bd6b05ba6a6f074d6e8000160e99f
noncomputable def c786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3211428300218) c786trl c786trr
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1337301461965) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x15ad4b5a80b59ba7074eb5816b00160e9bab07160e000ae9880010000), (unpackWindows 8 3 5 0xbaeed4dc076aeeb4dd676a40038000), c786t⟩
theorem c786tlll_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlll.values = true := by
  decide +kernel
theorem c786tllr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tllr.values = true := by
  decide +kernel
theorem c786tll_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612112922460) c786tlll c786tllr (by decide +kernel) c786tlll_closed c786tllr_closed
theorem c786tlrl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlrl.values = true := by
  decide +kernel
theorem c786tlrr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlrr.values = true := by
  decide +kernel
theorem c786tlr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612089875137) c786tlrl c786tlrr (by decide +kernel) c786tlrl_closed c786tlrr_closed
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612170737500) c786tll c786tlr (by decide +kernel) c786tll_closed c786tlr_closed
theorem c786trll_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trll.values = true := by
  decide +kernel
theorem c786trlr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trlr.values = true := by
  decide +kernel
theorem c786trl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31891207306) c786trll c786trlr (by decide +kernel) c786trll_closed c786trlr_closed
theorem c786trr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trr.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3211428300218) c786trl c786trr (by decide +kernel) c786trl_closed c786trr_closed
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 2) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1337301461965) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 21781231387
noncomputable def c787tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c40031fc0c4330c00000300c0f0303f0c
noncomputable def c787tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f7fff10c0f7fcf1ffcc400f1fc3c7f3f1
noncomputable def c787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c787tll c787tlr
noncomputable def c787trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03800f200fc8f3320f3f4f0323f0c8ff32
noncomputable def c787trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fcffce000fcfcce3cc38ff0e3c338f3ce
noncomputable def c787tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c787trl c787trr
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c787t⟩
theorem c787tll_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tll.values = true := by
  decide +kernel
theorem c787tlr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tlr.values = true := by
  decide +kernel
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c787tll c787tlr (by decide +kernel) c787tll_closed c787tlr_closed
theorem c787trl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787trl.values = true := by
  decide +kernel
theorem c787trr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787trr.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c787trl c787trr (by decide +kernel) c787trl_closed c787trr_closed
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 2) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 23061231387
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc7fff1ffcc7f0f1ff3c7f031ff0c43f0c00000330c000c7f331
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffce030fcf0ce3f338f3ce3ccc8ff320f0f4f0323f0c800f2
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 2) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 725231487
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7f3c00c433c0003c00f0f0f3c
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccccef0f7c3203cbcce
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 2581231587
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c8c33df0cf4033dcc0f4f03dc0cf7f031000c700313ccf000000ccf3333cfccf0303d
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff33f3ccf3f33fcccfc333ccccf0f33ff0cecc3c8f0cef03c800f2c03c8c0f20c3c80ccf
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 2) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 3861231587
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f1fffc7f0f1fccc7ff31ff3c40031fc0c4333c000000c000fcf3fc31
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce0333cfcce03c38f0ce3cf38ff32003c8fc320f0f4f0323ccc8030e
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 2) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 7701231587
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf1fcfc7ff31ff0c7f331fc3c40031fc0c4333c0000003000fcf00c31
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff380ccf3c338fcce3cf38f3323fcc8f0320c0f43c3d3f0c800f2
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 2) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 8981231587
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0323ccf7f33d00cf4f03dfc0f4333d00cc40031fc0c4f33c00000333cfccf0303d
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f33ffccf0333cf0cefc3383ccf3f3c80cf20f3c8f0f2003c830f2fc3cbfcf2
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 10261231587
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f10f3c7fcf10c3c7f331ffcc7f0f1030c40031fc0c4333c000000f000fcf3fc31
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff380ccf00f38f0ce3f338f3ce3fcc803323ccc8f0320c0f43c3d3f0c800f2
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 2) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 14101231587
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff3c0c800f23c33bf03100000333c000c4303d
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 2) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 15381231587
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33dfccf4303dfc0f4333dfccf0003100000333c3ccf3f031
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fc0cff0f3fcfcfffc3c8f0cefc0c800f23c3cbf0ce
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 2) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 20501231587
noncomputable def c797tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b52f9a9f50ed4c14a7d43b533529f50ed4960a7d4000e02c1ed0003a9f37b40000000040000041f3100000137cc400ed4a94a7d4
noncomputable def c797tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xed4be6facd3b53053eb34ed4cd4facd3b52583eb34003be6269500000008a040003e62281000e0009a54ed4a94facd
noncomputable def c797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019115209345) c797tll c797tlr
noncomputable def c797trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6a6a58294f9a9aa94a53e6a6b05294f9a9acd4a53e01db07cd228076cdf348a00013114e08076800048a01daa7cd2280768005826
noncomputable def c797trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76cd4f9a70000f9be67c076a94f9a701db053e69da9acdf353e6a6a02c14f9a9aa9f353e6a6b07cd4f8000160f99f
noncomputable def c797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1828245120318) c797trl c797trr
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x26f9c1f353e602c1f37960f9a9f053d4a7be6a2c15352a0a5294a000af9880010000), (unpackWindows 4 3 5 0x1da76a40038000), c797t⟩
theorem c797tll_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tll.values = true := by
  decide +kernel
theorem c797tlr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tlr.values = true := by
  decide +kernel
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019115209345) c797tll c797tlr (by decide +kernel) c797tll_closed c797tlr_closed
theorem c797trl_closed : every (GhostNGram.checkLocal c797M c797S 2) c797trl.values = true := by
  decide +kernel
theorem c797trr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797trr.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1828245120318) c797trl c797trr (by decide +kernel) c797trl_closed c797trr_closed
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 2) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 21781231587
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcce033fc0ff23c0c800f23c33803f10c0f4003100000333cfc0c433fd
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 2) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 23061231587
noncomputable def c799tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c40031fc0c4333c00000303c0f0f03f3c
noncomputable def c799tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f4303d0f0f7f3f1ffcc7f0f1ff3c7fff1
noncomputable def c799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c799tll c799tlr
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fcffce003fcfcce3fc38f0ce3cf38fc0e00fc8f00e3fcc8f0323f0c8f332003c8f30e
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c799t⟩
theorem c799tll_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tll.values = true := by
  decide +kernel
theorem c799tlr_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tlr.values = true := by
  decide +kernel
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c799tll c799tlr (by decide +kernel) c799tll_closed c799tlr_closed
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 2) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 1566831207
noncomputable def c800tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03133303ccc0000c7c0c00000000c0303000cc0
noncomputable def c800tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0320ccf7f33d3c0c8303d0ccc4f331fccc7f03d
noncomputable def c800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c800tll c800tlr
noncomputable def c800trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cce3c33bf0ce03338fcf23c3cbf0f2033cbfcf2
noncomputable def c800trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30f00c3c330f3cc3c0cc3ff33803030030c000f
noncomputable def c800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c800trl c800trr
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c800t⟩
theorem c800tll_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tll.values = true := by
  decide +kernel
theorem c800tlr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tlr.values = true := by
  decide +kernel
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c800tll c800tlr (by decide +kernel) c800tll_closed c800tlr_closed
theorem c800trl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trl.values = true := by
  decide +kernel
theorem c800trr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trr.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c800trl c800trr (by decide +kernel) c800trl_closed c800trr_closed
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 2) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 1694831207
noncomputable def c801tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc310f033c000c40c00003000cc030c0
noncomputable def c801tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d30f7c3d3cf7cf10cc4f31fcc7ff1
noncomputable def c801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c801tll c801tlr
noncomputable def c801trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xceffcbc0efc380f2fff7c32fccbcf2
noncomputable def c801trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c303f338fceff38c0f
noncomputable def c801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c801trl c801trr
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c801t⟩
theorem c801tll_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tll.values = true := by
  decide +kernel
theorem c801tlr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tlr.values = true := by
  decide +kernel
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c801tll c801tlr (by decide +kernel) c801tll_closed c801tlr_closed
theorem c801trl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801trl.values = true := by
  decide +kernel
theorem c801trr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801trr.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c801trl c801trr (by decide +kernel) c801trl_closed c801trr_closed
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 2206831207
noncomputable def c802tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c4ccc0f3300003130303c0c000003c000003000cc0
noncomputable def c802tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c8333dfccf4f032fccc4303d00cc433313ccc7f03d
noncomputable def c802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c802tll c802tlr
noncomputable def c802trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf338f0cefc3380cce3f3cbfcf23c3cbf0f2033c830ce
noncomputable def c802trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30f00c3c330f3cc3c3cf3ff33803330c3ccf00f
noncomputable def c802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c802trl c802trr
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c802t⟩
theorem c802tll_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tll.values = true := by
  decide +kernel
theorem c802tlr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tlr.values = true := by
  decide +kernel
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c802tll c802tlr (by decide +kernel) c802tll_closed c802tlr_closed
theorem c802trl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802trl.values = true := by
  decide +kernel
theorem c802trr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802trr.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c802trl c802trr (by decide +kernel) c802trl_closed c802trr_closed
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 2) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 2334831207
noncomputable def c803tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc310f033c000c40c00003000cc030c0
noncomputable def c803tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d30f7c3d3cf7cf10cc4f31fcc7ff1
noncomputable def c803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c803tll c803tlr
noncomputable def c803trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xceffcbc0efc380f2fff7c32fccbcf2
noncomputable def c803trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c333f338fceff38c0f
noncomputable def c803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c803trl c803trr
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c803t⟩
theorem c803tll_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tll.values = true := by
  decide +kernel
theorem c803tlr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tlr.values = true := by
  decide +kernel
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c803tll c803tlr (by decide +kernel) c803tll_closed c803tlr_closed
theorem c803trl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803trl.values = true := by
  decide +kernel
theorem c803trr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803trr.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c803trl c803trr (by decide +kernel) c803trl_closed c803trr_closed
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 2526831207
noncomputable def c804tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c73c000c4c3103030c00003000cc003c0
noncomputable def c804tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f4f3dfcf7ff13cc7f31f3c4c3d
noncomputable def c804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c804tll c804tlr
noncomputable def c804trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33bf0e0338ccef3cbff2f0cbf3203cbc0e
noncomputable def c804trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c3f3ff3833303ccc0f
noncomputable def c804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c804trl c804trr
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c804t⟩
theorem c804tll_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tll.values = true := by
  decide +kernel
theorem c804tlr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tlr.values = true := by
  decide +kernel
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c804tll c804tlr (by decide +kernel) c804tll_closed c804tlr_closed
theorem c804trl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804trl.values = true := by
  decide +kernel
theorem c804trr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804trr.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c804trl c804trr (by decide +kernel) c804trl_closed c804trr_closed
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 2590831207
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c80f2f0f4cfdf3f40f1c3c70310000031f0c4c3d
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3fc0e3338ff2f3c83f2ffcbcce
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 3870831207
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbc3df0cbc310000031c0c4c3d
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fcce33cbcf2333830f
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 5534831207
noncomputable def c807tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c4031f0c7f310c00f000000c00f003f00
noncomputable def c807tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbffd30cbc323cf7f3d00f4c3df0f7cfd
noncomputable def c807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c807tll c807tlr
noncomputable def c807trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fcce3f3bfcef03bf0e03cbcf2ffc8cce
noncomputable def c807trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3f3c3030f0c30f0cc0f
noncomputable def c807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c807trl c807trr
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c807t⟩
theorem c807tll_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tll.values = true := by
  decide +kernel
theorem c807tlr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tlr.values = true := by
  decide +kernel
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c807tll c807tlr (by decide +kernel) c807tll_closed c807tlr_closed
theorem c807trl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807trl.values = true := by
  decide +kernel
theorem c807trr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807trr.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c807trl c807trr (by decide +kernel) c807trl_closed c807trr_closed
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 6174831207
noncomputable def c808tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4031f0c43310f00fc00000cc0f303fc0
noncomputable def c808tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccbcfdfff7c320cf4f3dffc4c3df0f7f3d
noncomputable def c808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c808tll c808tlr
noncomputable def c808trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff38ccef338fceffcbc0e33cbcf23fcbf0e
noncomputable def c808trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0fcf3f3cccc0f3c3ccc0f
noncomputable def c808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c808trl c808trr
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c808t⟩
theorem c808tll_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tll.values = true := by
  decide +kernel
theorem c808tlr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tlr.values = true := by
  decide +kernel
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c808tll c808tlr (by decide +kernel) c808tll_closed c808tlr_closed
theorem c808trl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808trl.values = true := by
  decide +kernel
theorem c808trr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808trr.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c808trl c808trr (by decide +kernel) c808trl_closed c808trr_closed
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 7710831227
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf1fcfc7ff31ff0c7f331fc3c40031fc0c40f00000000300030300c31
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3cf3ce3c338fcce3ff38f3323fcc8f0320c0f43c3d3f0c800f2
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 2) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 7710831247
noncomputable def c810tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7031f0c7c0c000000c3030031
noncomputable def c810tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f4f3dfcf4c3dfcc7cf1ffc7c3d
noncomputable def c810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c810tll c810tlr
noncomputable def c810trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3bff2f038cf2f0cbf3203cbcf2
noncomputable def c810trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0ff338fceff3bc0f
noncomputable def c810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c810trl c810trr
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c810t⟩
theorem c810tll_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tll.values = true := by
  decide +kernel
theorem c810tlr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tlr.values = true := by
  decide +kernel
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c810tll c810tlr (by decide +kernel) c810tll_closed c810tlr_closed
theorem c810trl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810trl.values = true := by
  decide +kernel
theorem c810trr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810trr.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c810trl c810trr (by decide +kernel) c810trl_closed c810trr_closed
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 7710831327
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdfcf7cfdf0f7ff130f4f3dfcc4031f0c4c0c000000cf033cf1
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303cfceff3bc0f333bc0efc3bcf2fcc80f2ffcbcce
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 7710831347
noncomputable def c812tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7c31fcc7c0c000000c3030031
noncomputable def c812tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbcfdfff4f3d00f4c3df0f7f3d
noncomputable def c812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c812tll c812tlr
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cc0f3f3bfcef03cccef03bf0ef3c8f32fcc80f2ffcbcce
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c812t⟩
theorem c812tll_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tll.values = true := by
  decide +kernel
theorem c812tlr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tlr.values = true := by
  decide +kernel
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c812tll c812tlr (by decide +kernel) c812tll_closed c812tlr_closed
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 7710831427
noncomputable def c813tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3100f0c3cf0f0f000000c00f003f00
noncomputable def c813tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f4f3dfcf403dfcc7cf1ffc4c3d
noncomputable def c813tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c813tll c813tlr
noncomputable def c813trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef3cbff2f03bf3230cbc323cc80f2
noncomputable def c813trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0ff338fceff3bc0f
noncomputable def c813tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c813trl c813trr
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c813t⟩
theorem c813tll_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tll.values = true := by
  decide +kernel
theorem c813tlr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tlr.values = true := by
  decide +kernel
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c813tll c813tlr (by decide +kernel) c813tll_closed c813tlr_closed
theorem c813trl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813trl.values = true := by
  decide +kernel
theorem c813trr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813trr.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c813trl c813trr (by decide +kernel) c813trl_closed c813trr_closed
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 7710831467
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cbcfdfff4f3d30f7c3dfcf7cf1f0c7f31f0f000000f0c3c00c7ff1
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cc0f3f3bfcef03cccef03bf0ef3c8f32fcc80f2ffcbcce
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 7710831527
noncomputable def c815tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00fc33f3cfc00f0c3c00000c00f03c3c
noncomputable def c815tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c7ff130f4331fff0031f0c7f31
noncomputable def c815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c815tll c815tlr
noncomputable def c815trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e03cbcf2ffcbc32fcf7cfdfff7f32
noncomputable def c815trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3ffce333bcce3f38c0f
noncomputable def c815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c815trl c815trr
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c815t⟩
theorem c815tll_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tll.values = true := by
  decide +kernel
theorem c815tlr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tlr.values = true := by
  decide +kernel
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c815tll c815tlr (by decide +kernel) c815tll_closed c815tlr_closed
theorem c815trl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815trl.values = true := by
  decide +kernel
theorem c815trr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815trr.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c815trl c815trr (by decide +kernel) c815trl_closed c815trr_closed
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 7710831547
noncomputable def c816tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c7c3c000003c30f0031
noncomputable def c816tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff7f3d30f7c3d3cf40fd
noncomputable def c816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c816tll c816tlr
noncomputable def c816trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e303bc0e3c383f2fcc80f2f3cbff2
noncomputable def c816trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00ff338fceff38c0f
noncomputable def c816tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c816trl c816trr
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816tll_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tll.values = true := by
  decide +kernel
theorem c816tlr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tlr.values = true := by
  decide +kernel
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c816tll c816tlr (by decide +kernel) c816tll_closed c816tlr_closed
theorem c816trl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816trl.values = true := by
  decide +kernel
theorem c816trr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816trr.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c816trl c816trr (by decide +kernel) c816trl_closed c816trr_closed
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 7710831567
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc4303dfc3c7fcf1fcfc7fc31fccc40031000000c3cfc0c7ff31
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cfcce3cf38ffce3fcc800f23c0c8fc323ccc8f0ce
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 2) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 8990831207
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32fff4c32fcf7c3d3cf7cfd00f7cf1ffc7c310000031fcc4c3d
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303cfceff3bc0f333bc0efc3bcf2fcc80f2ffcbcce
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 10654831207
noncomputable def c819tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcc7cf1ffc7c31000003130c4f31
noncomputable def c819tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbc32fccbffd3cf7f3df3f4032
noncomputable def c819tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c819tll c819tlr
noncomputable def c819trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce0338ccef33bc0effc800e303bf0e
noncomputable def c819trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f000c303003fc0f
noncomputable def c819tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c819trl c819trr
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c819t⟩
theorem c819tll_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tll.values = true := by
  decide +kernel
theorem c819tlr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tlr.values = true := by
  decide +kernel
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c819tll c819tlr (by decide +kernel) c819tll_closed c819tlr_closed
theorem c819trl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819trl.values = true := by
  decide +kernel
theorem c819trr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819trr.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c819trl c819trr (by decide +kernel) c819trl_closed c819trr_closed
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 11294831207
noncomputable def c820tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf10cc4f31fcc4c3100000c000c7c31
noncomputable def c820tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f32fff4032f0cbf3d30f7c3d3cf7cfd
noncomputable def c820tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c820tll c820tlr
noncomputable def c820trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccefc380ce3338c0ef3cbff2003bc0e
noncomputable def c820trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00fff380330cccc0f
noncomputable def c820tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c820trl c820trr
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c820t⟩
theorem c820tll_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tll.values = true := by
  decide +kernel
theorem c820tlr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tlr.values = true := by
  decide +kernel
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c820tll c820tlr (by decide +kernel) c820tll_closed c820tlr_closed
theorem c820trl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820trl.values = true := by
  decide +kernel
theorem c820trr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820trr.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c820trl c820trr (by decide +kernel) c820trl_closed c820trr_closed
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 11934831207
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2f0cbf32f3f4f3dfcf7ffd30f7cf1ffc7c310000031fcc7c3d
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ff03c00f303c30fff3bcce3f3bf0effcbc0e3338003
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 12574831207
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccbffdf0cbf3df0f4f3df3f7ff1fcc7cf1f0c400003000310cc4c3d
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303c033003fc0f3f38ccef33bc0ef3cbff2fc3bfce
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 14110831207
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf40310000cc0f303c31
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff33833f3cffcf2f0c80f233c8cce
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 15774831207
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccbffdf0cbf3df0f4f3df3f7ff1f3c4ff1fcc400000c7c3133c4c3d
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30fffce0c0fc3f0f38ccef33bc0ef3cbff2fc38fce
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 16414831207
noncomputable def c825tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3133c7c3100000c000c4331
noncomputable def c825tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcfdfff4f3dffc4c3df0f7f3d
noncomputable def c825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c825tll c825tlr
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3fff38333f0fc3ce333bccef0380f2f3cbff2fc38fce
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c825t⟩
theorem c825tll_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tll.values = true := by
  decide +kernel
theorem c825tlr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tlr.values = true := by
  decide +kernel
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c825tll c825tlr (by decide +kernel) c825tll_closed c825tlr_closed
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 16670831207
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff33bcf2333833f03cbc3df0cbc31000003130f4cf2
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 20510831227
noncomputable def c827tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf333c30c03330030c0000000c0c0300c30c
noncomputable def c827tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f7c3310c0f40331ff3300031fc0c4c331
noncomputable def c827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64716) c827tll c827tlr
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccfc333f3ccfcf0ce3f3cbfcf2fc3380cf23c3cbf0f2fc0c8f33dfccf4f032003c83cf2
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c827t⟩
theorem c827tll_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tll.values = true := by
  decide +kernel
theorem c827tlr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tlr.values = true := by
  decide +kernel
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64716) c827tll c827tlr (by decide +kernel) c827tll_closed c827tlr_closed
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 20510831247
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf7303d3c0f7f031000c700310c0f4fccc0f3333ccc333300000033330cccf3333fccc
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccff333f3ccfff0cecc3c8f0ce0ccffc0f2c03c8c0f2fc0c8c33df0cf4f032003c830f2
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197437) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 2) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197437) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 20510831287
noncomputable def c829tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7ccc00c7c31f3000cc00000c03300ccc
noncomputable def c829tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd3cf7f3df3f7c3df3c7ff130f433d
noncomputable def c829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c829tll c829tlr
noncomputable def c829trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33bc0efc38ccef3c8ff2fcc80f233cbff2
noncomputable def c829trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3fff3803fc0ffc3f
noncomputable def c829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c829trl c829trr
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c829t⟩
theorem c829tll_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tll.values = true := by
  decide +kernel
theorem c829tlr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tlr.values = true := by
  decide +kernel
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c829tll c829tlr (by decide +kernel) c829tll_closed c829tlr_closed
theorem c829trl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829trl.values = true := by
  decide +kernel
theorem c829trr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829trr.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c829trl c829trr (by decide +kernel) c829trl_closed c829trr_closed
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 20510831327
noncomputable def c830tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33030c3c33f0c0030c0c00003000303c0c
noncomputable def c830tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c7ff130f4331f330031f0c7f31
noncomputable def c830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c830tll c830tlr
noncomputable def c830trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e03cbcf2ffcbc32fcf7cfdfff7f32
noncomputable def c830trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfffce333bcce3f38c3f
noncomputable def c830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c830trl c830trr
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c830t⟩
theorem c830tll_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tll.values = true := by
  decide +kernel
theorem c830tlr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tlr.values = true := by
  decide +kernel
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c830tll c830tlr (by decide +kernel) c830tll_closed c830tlr_closed
theorem c830trl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830trl.values = true := by
  decide +kernel
theorem c830trr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830trr.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c830trl c830trr (by decide +kernel) c830trl_closed c830trr_closed
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 20510831347
noncomputable def c831tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3100c7c310cc4ccc00000c00333ccc
noncomputable def c831tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff7f3df3f433dffc4c3df0f4f3d
noncomputable def c831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c831tll c831tlr
noncomputable def c831trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3bff2f03bcf2fcc80f233c8ff2
noncomputable def c831trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff338fceff3bc3f
noncomputable def c831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c831trl c831trr
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c831t⟩
theorem c831tll_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tll.values = true := by
  decide +kernel
theorem c831tlr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tlr.values = true := by
  decide +kernel
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c831tll c831tlr (by decide +kernel) c831tll_closed c831tlr_closed
theorem c831trl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831trl.values = true := by
  decide +kernel
theorem c831trr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831trr.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c831trl c831trr (by decide +kernel) c831trl_closed c831trr_closed
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 20510831427
noncomputable def c832tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c0303cc00003c00fc03fc0
noncomputable def c832tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcc7cf1ffc7c3133f3cfc00c4331
noncomputable def c832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c832tll c832tlr
noncomputable def c832trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0380f2f3cbff2fff7c323cf7f3df3f7f32
noncomputable def c832trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfffce333bcce3f38c3f
noncomputable def c832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c832trl c832trr
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c832t⟩
theorem c832tll_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tll.values = true := by
  decide +kernel
theorem c832tlr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tlr.values = true := by
  decide +kernel
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c832tll c832tlr (by decide +kernel) c832tll_closed c832tlr_closed
theorem c832trl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832trl.values = true := by
  decide +kernel
theorem c832trr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832trr.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c832trl c832trr (by decide +kernel) c832trl_closed c832trr_closed
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 20510831447
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f4f3dfcf4c3df3c7ff1f0f433100c7c3133f000003000fcf3f3f31
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f3f3bfcef0fcccef03bf0ef3cbc32fcc80f2ffcbcce
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 20510831467
noncomputable def c834tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3100c7c310cc4cfc00000c003f3cfc
noncomputable def c834tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcfdfff4f3dffc4c3df0f7f3d
noncomputable def c834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c834tll c834tlr
noncomputable def c834trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338f0efc38c0e03cbcf2ffcbc0e
noncomputable def c834trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f3f3bfce00ffc3f
noncomputable def c834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c834trl c834trr
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c834t⟩
theorem c834tll_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tll.values = true := by
  decide +kernel
theorem c834tlr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tlr.values = true := by
  decide +kernel
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c834tll c834tlr (by decide +kernel) c834tll_closed c834tlr_closed
theorem c834trl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834trl.values = true := by
  decide +kernel
theorem c834trr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834trr.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c834trl c834trr (by decide +kernel) c834trl_closed c834trr_closed
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 20510831487
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f4f3dfcf4c3df3c7ff1f0f433100c7c3133f000003000fcf3f3f31
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f3f3bfcef0fcccef03bf0ef3cbc32fcc80f2ffcbcce
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part077
