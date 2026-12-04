import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c5337M : Machine 4 := unpackMachine4 20703047377
noncomputable def c5337tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf32303c8f3320cccb3332fccc800f1300cbc0cc000c0c0cc00f33c032
noncomputable def c5337tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0fc30ff3c30ff0c30cf0ff0030cc0f3003f0038c0ce3c00f3303
noncomputable def c5337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c5337tl c5337tr
noncomputable def c5337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c5337t⟩
theorem c5337tl_closed : every (GhostNGram.checkLocal c5337M c5337S 2) c5337tl.values = true := by
  decide +kernel
theorem c5337tr_closed : every (GhostNGram.checkLocal c5337M c5337S 2) c5337tr.values = true := by
  decide +kernel
theorem c5337t_closed : every (GhostNGram.checkLocal c5337M c5337S 2) c5337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c5337tl c5337tr (by decide +kernel) c5337tl_closed c5337tr_closed
noncomputable def c5337 : VerifiedNonhalting4 := ⟨c5337M,
  GhostNGram.check_neverHalts c5337M c5337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5337t_closed)⟩
noncomputable def c5338M : Machine 4 := unpackMachine4 20728647377
noncomputable def c5338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcfc333ff3fec3f83fe330c3f23fc433233c40300f300f10fc703e
noncomputable def c5338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5338t⟩
theorem c5338t_closed : every (GhostNGram.checkLocal c5338M c5338S 1) c5338t.values = true := by
  decide +kernel
noncomputable def c5338 : VerifiedNonhalting4 := ⟨c5338M,
  GhostNGram.check_neverHalts c5338M c5338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5338t_closed)⟩
noncomputable def c5339M : Machine 4 := unpackMachine4 20735047377
noncomputable def c5339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffcff8cc33f0c3f2c0f80f100c03cc0ccb0fe
noncomputable def c5339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5339t⟩
theorem c5339t_closed : every (GhostNGram.checkLocal c5339M c5339S 1) c5339t.values = true := by
  decide +kernel
noncomputable def c5339 : VerifiedNonhalting4 := ⟨c5339M,
  GhostNGram.check_neverHalts c5339M c5339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5339t_closed)⟩
noncomputable def c5340M : Machine 4 := unpackMachine4 20738255377
noncomputable def c5340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccffcfff03f330cfc3c3fc33203c43cd033003033c0ff00f303f2
noncomputable def c5340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5340t⟩
theorem c5340t_closed : every (GhostNGram.checkLocal c5340M c5340S 1) c5340t.values = true := by
  decide +kernel
noncomputable def c5340 : VerifiedNonhalting4 := ⟨c5340M,
  GhostNGram.check_neverHalts c5340M c5340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5340t_closed)⟩
noncomputable def c5341M : Machine 4 := unpackMachine4 20738263377
noncomputable def c5341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f100340cd03303cc00c0cf03fc0031
noncomputable def c5341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fff0ff33ff3ff3f0f03f03c83f2330cc3f
noncomputable def c5341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5341tl c5341tr
noncomputable def c5341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5341t⟩
theorem c5341tl_closed : every (GhostNGram.checkLocal c5341M c5341S 1) c5341tl.values = true := by
  decide +kernel
theorem c5341tr_closed : every (GhostNGram.checkLocal c5341M c5341S 1) c5341tr.values = true := by
  decide +kernel
theorem c5341t_closed : every (GhostNGram.checkLocal c5341M c5341S 1) c5341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5341tl c5341tr (by decide +kernel) c5341tl_closed c5341tr_closed
noncomputable def c5341 : VerifiedNonhalting4 := ⟨c5341M,
  GhostNGram.check_neverHalts c5341M c5341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5341t_closed)⟩
noncomputable def c5342M : Machine 4 := unpackMachine4 20738279377
noncomputable def c5342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203c43f10f34ff000c0cf00fc03cc
noncomputable def c5342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcffc0ff330cfc3c0ff0ff
noncomputable def c5342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5342tl c5342tr
noncomputable def c5342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5342t⟩
theorem c5342tl_closed : every (GhostNGram.checkLocal c5342M c5342S 1) c5342tl.values = true := by
  decide +kernel
theorem c5342tr_closed : every (GhostNGram.checkLocal c5342M c5342S 1) c5342tr.values = true := by
  decide +kernel
theorem c5342t_closed : every (GhostNGram.checkLocal c5342M c5342S 1) c5342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5342tl c5342tr (by decide +kernel) c5342tl_closed c5342tr_closed
noncomputable def c5342 : VerifiedNonhalting4 := ⟨c5342M,
  GhostNGram.check_neverHalts c5342M c5342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5342t_closed)⟩
noncomputable def c5343M : Machine 4 := unpackMachine4 20738295377
noncomputable def c5343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80f10f34ff000c033033c03cc
noncomputable def c5343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccffcfff33f330cfc3c0ff0ff
noncomputable def c5343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5343tl c5343tr
noncomputable def c5343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5343t⟩
theorem c5343tl_closed : every (GhostNGram.checkLocal c5343M c5343S 1) c5343tl.values = true := by
  decide +kernel
theorem c5343tr_closed : every (GhostNGram.checkLocal c5343M c5343S 1) c5343tr.values = true := by
  decide +kernel
theorem c5343t_closed : every (GhostNGram.checkLocal c5343M c5343S 1) c5343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5343tl c5343tr (by decide +kernel) c5343tl_closed c5343tr_closed
noncomputable def c5343 : VerifiedNonhalting4 := ⟨c5343M,
  GhostNGram.check_neverHalts c5343M c5343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5343t_closed)⟩
noncomputable def c5344M : Machine 4 := unpackMachine4 20738303377
noncomputable def c5344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80f10f3433203303cc00c0cf03fc0331
noncomputable def c5344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fff0ff33ff3ff30ff33f330cfc3c0fcf3f
noncomputable def c5344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5344tl c5344tr
noncomputable def c5344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5344t⟩
theorem c5344tl_closed : every (GhostNGram.checkLocal c5344M c5344S 1) c5344tl.values = true := by
  decide +kernel
theorem c5344tr_closed : every (GhostNGram.checkLocal c5344M c5344S 1) c5344tr.values = true := by
  decide +kernel
theorem c5344t_closed : every (GhostNGram.checkLocal c5344M c5344S 1) c5344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5344tl c5344tr (by decide +kernel) c5344tl_closed c5344tr_closed
noncomputable def c5344 : VerifiedNonhalting4 := ⟨c5344M,
  GhostNGram.check_neverHalts c5344M c5344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5344t_closed)⟩
noncomputable def c5345M : Machine 4 := unpackMachine4 20738311377
noncomputable def c5345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33ff3ffc0fccc33f0f0ff0cc80f10f34ff000c0cf00f303f2
noncomputable def c5345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5345t⟩
theorem c5345t_closed : every (GhostNGram.checkLocal c5345M c5345S 1) c5345t.values = true := by
  decide +kernel
noncomputable def c5345 : VerifiedNonhalting4 := ⟨c5345M,
  GhostNGram.check_neverHalts c5345M c5345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5345t_closed)⟩
noncomputable def c5346M : Machine 4 := unpackMachine4 20738319377
noncomputable def c5346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc83030fc43cd0cc8ff00f30cf000c00f00fc00f1
noncomputable def c5346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3ff00ff03f330c3c33f0c0ff
noncomputable def c5346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c5346tl c5346tr
noncomputable def c5346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5346t⟩
theorem c5346tl_closed : every (GhostNGram.checkLocal c5346M c5346S 1) c5346tl.values = true := by
  decide +kernel
theorem c5346tr_closed : every (GhostNGram.checkLocal c5346M c5346S 1) c5346tr.values = true := by
  decide +kernel
theorem c5346t_closed : every (GhostNGram.checkLocal c5346M c5346S 1) c5346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c5346tl c5346tr (by decide +kernel) c5346tl_closed c5346tr_closed
noncomputable def c5346 : VerifiedNonhalting4 := ⟨c5346M,
  GhostNGram.check_neverHalts c5346M c5346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5346t_closed)⟩
noncomputable def c5347M : Machine 4 := unpackMachine4 20738359377
noncomputable def c5347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33ff3ffc0fccc33f0f0ff0cc80f10ff4ff000c0cf00f303f2
noncomputable def c5347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5347t⟩
theorem c5347t_closed : every (GhostNGram.checkLocal c5347M c5347S 1) c5347t.values = true := by
  decide +kernel
noncomputable def c5347 : VerifiedNonhalting4 := ⟨c5347M,
  GhostNGram.check_neverHalts c5347M c5347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5347t_closed)⟩
noncomputable def c5348M : Machine 4 := unpackMachine4 20738375377
noncomputable def c5348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40f10fc4ff000c0cf00fc03cc
noncomputable def c5348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccffcfff03f0fc8cc33f0f0ff
noncomputable def c5348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5348tl c5348tr
noncomputable def c5348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5348t⟩
theorem c5348tl_closed : every (GhostNGram.checkLocal c5348M c5348S 1) c5348tl.values = true := by
  decide +kernel
theorem c5348tr_closed : every (GhostNGram.checkLocal c5348M c5348S 1) c5348tr.values = true := by
  decide +kernel
theorem c5348t_closed : every (GhostNGram.checkLocal c5348M c5348S 1) c5348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5348tl c5348tr (by decide +kernel) c5348tl_closed c5348tr_closed
noncomputable def c5348 : VerifiedNonhalting4 := ⟨c5348M,
  GhostNGram.check_neverHalts c5348M c5348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5348t_closed)⟩
noncomputable def c5349M : Machine 4 := unpackMachine4 20738383377
noncomputable def c5349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccffcfff03f330cfc3c3fc3320fc43fd0f3003033c0ff003c43f2
noncomputable def c5349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5349t⟩
theorem c5349t_closed : every (GhostNGram.checkLocal c5349M c5349S 1) c5349t.values = true := by
  decide +kernel
noncomputable def c5349 : VerifiedNonhalting4 := ⟨c5349M,
  GhostNGram.check_neverHalts c5349M c5349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5349t_closed)⟩
noncomputable def c5350M : Machine 4 := unpackMachine4 20738391377
noncomputable def c5350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33ff3ffc0fccc33f0f0ff0cc80f10ff4ff000c0cf00f303f2
noncomputable def c5350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5350t⟩
theorem c5350t_closed : every (GhostNGram.checkLocal c5350M c5350S 1) c5350t.values = true := by
  decide +kernel
noncomputable def c5350 : VerifiedNonhalting4 := ⟨c5350M,
  GhostNGram.check_neverHalts c5350M c5350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5350t_closed)⟩
noncomputable def c5351M : Machine 4 := unpackMachine4 20738399377
noncomputable def c5351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83f10ff43323fc03cc00c0cf00fc00f1
noncomputable def c5351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcffc0ff0f0cfc3c0ff0ff
noncomputable def c5351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c5351tl c5351tr
noncomputable def c5351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5351t⟩
theorem c5351tl_closed : every (GhostNGram.checkLocal c5351M c5351S 1) c5351tl.values = true := by
  decide +kernel
theorem c5351tr_closed : every (GhostNGram.checkLocal c5351M c5351S 1) c5351tr.values = true := by
  decide +kernel
theorem c5351t_closed : every (GhostNGram.checkLocal c5351M c5351S 1) c5351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c5351tl c5351tr (by decide +kernel) c5351tl_closed c5351tr_closed
noncomputable def c5351 : VerifiedNonhalting4 := ⟨c5351M,
  GhostNGram.check_neverHalts c5351M c5351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5351t_closed)⟩
noncomputable def c5352M : Machine 4 := unpackMachine4 21189447377
noncomputable def c5352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc0f33fcccfc3c0c00c3030c3c00cc
noncomputable def c5352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccf33fcccff3038f0e3fc43320fc83ce
noncomputable def c5352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c5352tl c5352tr
noncomputable def c5352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5352t⟩
theorem c5352tl_closed : every (GhostNGram.checkLocal c5352M c5352S 1) c5352tl.values = true := by
  decide +kernel
theorem c5352tr_closed : every (GhostNGram.checkLocal c5352M c5352S 1) c5352tr.values = true := by
  decide +kernel
theorem c5352t_closed : every (GhostNGram.checkLocal c5352M c5352S 1) c5352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c5352tl c5352tr (by decide +kernel) c5352tl_closed c5352tr_closed
noncomputable def c5352 : VerifiedNonhalting4 := ⟨c5352M,
  GhostNGram.check_neverHalts c5352M c5352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5352t_closed)⟩
noncomputable def c5353M : Machine 4 := unpackMachine4 21192647377
noncomputable def c5353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f10ccb0f1c0c40f10fc43cc3f30ccc00c3c0cf333fcc
noncomputable def c5353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcf0e33ccc0e0fc8ff20c38ff3
noncomputable def c5353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c5353tl c5353tr
noncomputable def c5353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5353t⟩
theorem c5353tl_closed : every (GhostNGram.checkLocal c5353M c5353S 1) c5353tl.values = true := by
  decide +kernel
theorem c5353tr_closed : every (GhostNGram.checkLocal c5353M c5353S 1) c5353tr.values = true := by
  decide +kernel
theorem c5353t_closed : every (GhostNGram.checkLocal c5353M c5353S 1) c5353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c5353tl c5353tr (by decide +kernel) c5353tl_closed c5353tr_closed
noncomputable def c5353 : VerifiedNonhalting4 := ⟨c5353M,
  GhostNGram.check_neverHalts c5353M c5353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5353t_closed)⟩
noncomputable def c5354M : Machine 4 := unpackMachine4 21215047377
noncomputable def c5354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10f33fcc03c7f0c00c00f0f033ccc
noncomputable def c5354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc03f33fccf30fc8c0e3c38ff3
noncomputable def c5354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5354tl c5354tr
noncomputable def c5354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5354t⟩
theorem c5354tl_closed : every (GhostNGram.checkLocal c5354M c5354S 1) c5354tl.values = true := by
  decide +kernel
theorem c5354tr_closed : every (GhostNGram.checkLocal c5354M c5354S 1) c5354tr.values = true := by
  decide +kernel
theorem c5354t_closed : every (GhostNGram.checkLocal c5354M c5354S 1) c5354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5354tl c5354tr (by decide +kernel) c5354tl_closed c5354tr_closed
noncomputable def c5354 : VerifiedNonhalting4 := ⟨c5354M,
  GhostNGram.check_neverHalts c5354M c5354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5354t_closed)⟩
noncomputable def c5355M : Machine 4 := unpackMachine4 21227847377
noncomputable def c5355t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03f0c3fc03f20ccf833f3003c40f32000c0f0cc00f30f0f2
noncomputable def c5355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c5355t⟩
theorem c5355t_closed : every (GhostNGram.checkLocal c5355M c5355S 2) c5355t.values = true := by
  decide +kernel
noncomputable def c5355 : VerifiedNonhalting4 := ⟨c5355M,
  GhostNGram.check_neverHalts c5355M c5355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5355t_closed)⟩
noncomputable def c5356M : Machine 4 := unpackMachine4 21237447377
noncomputable def c5356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fcf3e0fc8c3e33cc0f10f33fcc0330030f033f0cf330332
noncomputable def c5356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5356t⟩
theorem c5356t_closed : every (GhostNGram.checkLocal c5356M c5356S 1) c5356t.values = true := by
  decide +kernel
noncomputable def c5356 : VerifiedNonhalting4 := ⟨c5356M,
  GhostNGram.check_neverHalts c5356M c5356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5356t_closed)⟩
noncomputable def c5357M : Machine 4 := unpackMachine4 21243847377
noncomputable def c5357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fc0fe30f8f3e33cc332ff300f1f330030f033f0c0f303f2
noncomputable def c5357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5357t⟩
theorem c5357t_closed : every (GhostNGram.checkLocal c5357M c5357S 1) c5357t.values = true := by
  decide +kernel
noncomputable def c5357 : VerifiedNonhalting4 := ⟨c5357M,
  GhostNGram.check_neverHalts c5357M c5357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5357t_closed)⟩
noncomputable def c5358M : Machine 4 := unpackMachine4 21247047377
noncomputable def c5358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10f33fcc03c7f0c00c03f0f033ccc
noncomputable def c5358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fccf30fc8c3e3cf8ff3
noncomputable def c5358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5358tl c5358tr
noncomputable def c5358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5358t⟩
theorem c5358tl_closed : every (GhostNGram.checkLocal c5358M c5358S 1) c5358tl.values = true := by
  decide +kernel
theorem c5358tr_closed : every (GhostNGram.checkLocal c5358M c5358S 1) c5358tr.values = true := by
  decide +kernel
theorem c5358t_closed : every (GhostNGram.checkLocal c5358M c5358S 1) c5358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5358tl c5358tr (by decide +kernel) c5358tl_closed c5358tr_closed
noncomputable def c5358 : VerifiedNonhalting4 := ⟨c5358M,
  GhostNGram.check_neverHalts c5358M c5358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5358t_closed)⟩
noncomputable def c5359M : Machine 4 := unpackMachine4 21250279377
noncomputable def c5359tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf303ff03ffc0f3f0000c0f0f00cfc00ff0
noncomputable def c5359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff340fcd0ff3433cd003c40ff13c334f3cd
noncomputable def c5359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c5359tll c5359tlr
noncomputable def c5359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffccffff3ffc33ff30fffc3ff03ffc30ff303ffc0ff0ffcc03f203fc833f3f00fc03ff
noncomputable def c5359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c5359tl c5359tr
noncomputable def c5359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c5359t⟩
theorem c5359tll_closed : every (GhostNGram.checkLocal c5359M c5359S 2) c5359tll.values = true := by
  decide +kernel
theorem c5359tlr_closed : every (GhostNGram.checkLocal c5359M c5359S 2) c5359tlr.values = true := by
  decide +kernel
theorem c5359tl_closed : every (GhostNGram.checkLocal c5359M c5359S 2) c5359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c5359tll c5359tlr (by decide +kernel) c5359tll_closed c5359tlr_closed
theorem c5359tr_closed : every (GhostNGram.checkLocal c5359M c5359S 2) c5359tr.values = true := by
  decide +kernel
theorem c5359t_closed : every (GhostNGram.checkLocal c5359M c5359S 2) c5359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c5359tl c5359tr (by decide +kernel) c5359tl_closed c5359tr_closed
noncomputable def c5359 : VerifiedNonhalting4 := ⟨c5359M,
  GhostNGram.check_neverHalts c5359M c5359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5359t_closed)⟩
noncomputable def c5360M : Machine 4 := unpackMachine4 21250303377
noncomputable def c5360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0d00c40f100c00cc0f3000d
noncomputable def c5360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff0fc8cf3ff3433203c8ff3
noncomputable def c5360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5360tl c5360tr
noncomputable def c5360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5360t⟩
theorem c5360tl_closed : every (GhostNGram.checkLocal c5360M c5360S 1) c5360tl.values = true := by
  decide +kernel
theorem c5360tr_closed : every (GhostNGram.checkLocal c5360M c5360S 1) c5360tr.values = true := by
  decide +kernel
theorem c5360t_closed : every (GhostNGram.checkLocal c5360M c5360S 1) c5360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5360tl c5360tr (by decide +kernel) c5360tl_closed c5360tr_closed
noncomputable def c5360 : VerifiedNonhalting4 := ⟨c5360M,
  GhostNGram.check_neverHalts c5360M c5360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5360t_closed)⟩
noncomputable def c5361M : Machine 4 := unpackMachine4 21250319377
noncomputable def c5361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fcff30fc8cf330fffcdfc37ccd03c403003303ccf034332
noncomputable def c5361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5361t⟩
theorem c5361t_closed : every (GhostNGram.checkLocal c5361M c5361S 1) c5361t.values = true := by
  decide +kernel
noncomputable def c5361 : VerifiedNonhalting4 := ⟨c5361M,
  GhostNGram.check_neverHalts c5361M c5361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5361t_closed)⟩
noncomputable def c5362M : Machine 4 := unpackMachine4 21250383377
noncomputable def c5362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fc3f2fff433233cc3fd33f7cfd0fc40300f300f1f0f4ffd
noncomputable def c5362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5362t⟩
theorem c5362t_closed : every (GhostNGram.checkLocal c5362M c5362S 1) c5362t.values = true := by
  decide +kernel
noncomputable def c5362 : VerifiedNonhalting4 := ⟨c5362M,
  GhostNGram.check_neverHalts c5362M c5362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5362t_closed)⟩
noncomputable def c5363M : Machine 4 := unpackMachine4 21250399377
noncomputable def c5363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fc8cf33fcfcfdfff40f100c03ccf0f4332
noncomputable def c5363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5363t⟩
theorem c5363t_closed : every (GhostNGram.checkLocal c5363M c5363S 1) c5363t.values = true := by
  decide +kernel
noncomputable def c5363 : VerifiedNonhalting4 := ⟨c5363M,
  GhostNGram.check_neverHalts c5363M c5363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5363t_closed)⟩
noncomputable def c5364M : Machine 4 := unpackMachine4 21333447377
noncomputable def c5364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fffcefc3bcce33cc00e0cc83f20f300303030f0c03c7c0e
noncomputable def c5364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5364t⟩
theorem c5364t_closed : every (GhostNGram.checkLocal c5364M c5364S 1) c5364t.values = true := by
  decide +kernel
noncomputable def c5364 : VerifiedNonhalting4 := ⟨c5364M,
  GhostNGram.check_neverHalts c5364M c5364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5364t_closed)⟩
noncomputable def c5365M : Machine 4 := unpackMachine4 21343047377
noncomputable def c5365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fcff3ff38cf330fff0e0fcbc0e03c403003303cc0ccbcce
noncomputable def c5365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5365t⟩
theorem c5365t_closed : every (GhostNGram.checkLocal c5365M c5365S 1) c5365t.values = true := by
  decide +kernel
noncomputable def c5365 : VerifiedNonhalting4 := ⟨c5365M,
  GhostNGram.check_neverHalts c5365M c5365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5365t_closed)⟩
noncomputable def c5366M : Machine 4 := unpackMachine4 21365447377
noncomputable def c5366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f10cc83cc00c00f03330fcc
noncomputable def c5366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333ffffe0cfbf3ef3f8cf3
noncomputable def c5366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c5366tl c5366tr
noncomputable def c5366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5366t⟩
theorem c5366tl_closed : every (GhostNGram.checkLocal c5366M c5366S 1) c5366tl.values = true := by
  decide +kernel
theorem c5366tr_closed : every (GhostNGram.checkLocal c5366M c5366S 1) c5366tr.values = true := by
  decide +kernel
theorem c5366t_closed : every (GhostNGram.checkLocal c5366M c5366S 1) c5366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c5366tl c5366tr (by decide +kernel) c5366tl_closed c5366tr_closed
noncomputable def c5366 : VerifiedNonhalting4 := ⟨c5366M,
  GhostNGram.check_neverHalts c5366M c5366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5366t_closed)⟩
noncomputable def c5367M : Machine 4 := unpackMachine4 21375047377
noncomputable def c5367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffff8cf33fcc3f2f0f80f100c03cc0ccbcfe
noncomputable def c5367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5367t⟩
theorem c5367t_closed : every (GhostNGram.checkLocal c5367M c5367S 1) c5367t.values = true := by
  decide +kernel
noncomputable def c5367 : VerifiedNonhalting4 := ⟨c5367M,
  GhostNGram.check_neverHalts c5367M c5367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5367t_closed)⟩
noncomputable def c5368M : Machine 4 := unpackMachine4 21397447377
noncomputable def c5368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f3fcfc3f33fc30e0cc83f23f3003033303cc03c4cf3
noncomputable def c5368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5368t⟩
theorem c5368t_closed : every (GhostNGram.checkLocal c5368M c5368S 1) c5368t.values = true := by
  decide +kernel
noncomputable def c5368 : VerifiedNonhalting4 := ⟨c5368M,
  GhostNGram.check_neverHalts c5368M c5368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5368t_closed)⟩
noncomputable def c5369M : Machine 4 := unpackMachine4 21400647377
noncomputable def c5369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f10cc80f20f30fcc00c00cc3330031
noncomputable def c5369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f33ccff330fff3f
noncomputable def c5369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c5369tl c5369tr
noncomputable def c5369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5369t⟩
theorem c5369tl_closed : every (GhostNGram.checkLocal c5369M c5369S 1) c5369tl.values = true := by
  decide +kernel
theorem c5369tr_closed : every (GhostNGram.checkLocal c5369M c5369S 1) c5369tr.values = true := by
  decide +kernel
theorem c5369t_closed : every (GhostNGram.checkLocal c5369M c5369S 1) c5369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c5369tl c5369tr (by decide +kernel) c5369tl_closed c5369tr_closed
noncomputable def c5369 : VerifiedNonhalting4 := ⟨c5369M,
  GhostNGram.check_neverHalts c5369M c5369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5369t_closed)⟩
noncomputable def c5370M : Machine 4 := unpackMachine4 21407047377
noncomputable def c5370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf0efc383f20fc43320c3bfcc0f30fcc333003003c00ccf3300f1
noncomputable def c5370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfcc3ff0fccffffcfcf33fcff33f0ccf3333cc03f
noncomputable def c5370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c5370tl c5370tr
noncomputable def c5370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5370t⟩
theorem c5370tl_closed : every (GhostNGram.checkLocal c5370M c5370S 1) c5370tl.values = true := by
  decide +kernel
theorem c5370tr_closed : every (GhostNGram.checkLocal c5370M c5370S 1) c5370tr.values = true := by
  decide +kernel
theorem c5370t_closed : every (GhostNGram.checkLocal c5370M c5370S 1) c5370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c5370tl c5370tr (by decide +kernel) c5370tl_closed c5370tr_closed
noncomputable def c5370 : VerifiedNonhalting4 := ⟨c5370M,
  GhostNGram.check_neverHalts c5370M c5370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5370t_closed)⟩
noncomputable def c5371M : Machine 4 := unpackMachine4 21429447377
noncomputable def c5371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f10cc83cc00c00f03330fcc
noncomputable def c5371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f33ccff3f0fccff
noncomputable def c5371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c5371tl c5371tr
noncomputable def c5371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5371t⟩
theorem c5371tl_closed : every (GhostNGram.checkLocal c5371M c5371S 1) c5371tl.values = true := by
  decide +kernel
theorem c5371tr_closed : every (GhostNGram.checkLocal c5371M c5371S 1) c5371tr.values = true := by
  decide +kernel
theorem c5371t_closed : every (GhostNGram.checkLocal c5371M c5371S 1) c5371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c5371tl c5371tr (by decide +kernel) c5371tl_closed c5371tr_closed
noncomputable def c5371 : VerifiedNonhalting4 := ⟨c5371M,
  GhostNGram.check_neverHalts c5371M c5371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5371t_closed)⟩
noncomputable def c5372M : Machine 4 := unpackMachine4 21432647377
noncomputable def c5372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f3fcfc3f33fc33e0cc83f23f3003033303cc03c4cf3
noncomputable def c5372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5372t⟩
theorem c5372t_closed : every (GhostNGram.checkLocal c5372M c5372S 1) c5372t.values = true := by
  decide +kernel
noncomputable def c5372 : VerifiedNonhalting4 := ⟨c5372M,
  GhostNGram.check_neverHalts c5372M c5372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5372t_closed)⟩
noncomputable def c5373M : Machine 4 := unpackMachine4 21439047377
noncomputable def c5373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3320fc833e0f30fcc00c00cc33300f1
noncomputable def c5373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f3fccc3ff0fff3f
noncomputable def c5373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c5373tl c5373tr
noncomputable def c5373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5373t⟩
theorem c5373tl_closed : every (GhostNGram.checkLocal c5373M c5373S 1) c5373tl.values = true := by
  decide +kernel
theorem c5373tr_closed : every (GhostNGram.checkLocal c5373M c5373S 1) c5373tr.values = true := by
  decide +kernel
theorem c5373t_closed : every (GhostNGram.checkLocal c5373M c5373S 1) c5373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c5373tl c5373tr (by decide +kernel) c5373tl_closed c5373tr_closed
noncomputable def c5373 : VerifiedNonhalting4 := ⟨c5373M,
  GhostNGram.check_neverHalts c5373M c5373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5373t_closed)⟩
noncomputable def c5374M : Machine 4 := unpackMachine4 20674247397
noncomputable def c5374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc30330fccff03c40f200c00cc0f303f2
noncomputable def c5374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5374t⟩
theorem c5374t_closed : every (GhostNGram.checkLocal c5374M c5374S 1) c5374t.values = true := by
  decide +kernel
noncomputable def c5374 : VerifiedNonhalting4 := ⟨c5374M,
  GhostNGram.check_neverHalts c5374M c5374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5374t_closed)⟩
noncomputable def c5375M : Machine 4 := unpackMachine4 21035847397
noncomputable def c5375tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10f30fccff30ccc00c00f00333ccc
noncomputable def c5375tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef3c83f2ffc8f3200c8c32f0cbf32
noncomputable def c5375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5375tll c5375tlr
noncomputable def c5375trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc30c0cf03fc0cc03f0f8f3efcfbc03
noncomputable def c5375trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c5375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c5375trl c5375trr
noncomputable def c5375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c5375tl c5375tr
noncomputable def c5375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5375t⟩
theorem c5375tll_closed : every (GhostNGram.checkLocal c5375M c5375S 1) c5375tll.values = true := by
  decide +kernel
theorem c5375tlr_closed : every (GhostNGram.checkLocal c5375M c5375S 1) c5375tlr.values = true := by
  decide +kernel
theorem c5375tl_closed : every (GhostNGram.checkLocal c5375M c5375S 1) c5375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5375tll c5375tlr (by decide +kernel) c5375tll_closed c5375tlr_closed
theorem c5375trl_closed : every (GhostNGram.checkLocal c5375M c5375S 1) c5375trl.values = true := by
  decide +kernel
theorem c5375trr_closed : every (GhostNGram.checkLocal c5375M c5375S 1) c5375trr.values = true := by
  decide +kernel
theorem c5375tr_closed : every (GhostNGram.checkLocal c5375M c5375S 1) c5375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c5375trl c5375trr (by decide +kernel) c5375trl_closed c5375trr_closed
theorem c5375t_closed : every (GhostNGram.checkLocal c5375M c5375S 1) c5375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c5375tl c5375tr (by decide +kernel) c5375tl_closed c5375tr_closed
noncomputable def c5375 : VerifiedNonhalting4 := ⟨c5375M,
  GhostNGram.check_neverHalts c5375M c5375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5375t_closed)⟩
noncomputable def c5376M : Machine 4 := unpackMachine4 21186311397
noncomputable def c5376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc0f33fccf033f0c00c0cf03fc00cc
noncomputable def c5376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fccf30cc83f20cccff3
noncomputable def c5376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5376tl c5376tr
noncomputable def c5376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5376t⟩
theorem c5376tl_closed : every (GhostNGram.checkLocal c5376M c5376S 1) c5376tl.values = true := by
  decide +kernel
theorem c5376tr_closed : every (GhostNGram.checkLocal c5376M c5376S 1) c5376tr.values = true := by
  decide +kernel
theorem c5376t_closed : every (GhostNGram.checkLocal c5376M c5376S 1) c5376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5376tl c5376tr (by decide +kernel) c5376tl_closed c5376tr_closed
noncomputable def c5376 : VerifiedNonhalting4 := ⟨c5376M,
  GhostNGram.check_neverHalts c5376M c5376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5376t_closed)⟩
noncomputable def c5377M : Machine 4 := unpackMachine4 21259847397
noncomputable def c5377tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc400f1c03c4c3cc000c003ccc0f30f031
noncomputable def c5377tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30038c3f20003803f23cfc40032c00cb03f2
noncomputable def c5377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c5377tll c5377tlr
noncomputable def c5377tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3fc3f330c3ff0f330c0cc0f3333ccccfce03f3b0fcec0f3b00ce0c33803ce30f383fce
noncomputable def c5377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c5377tl c5377tr
noncomputable def c5377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c5377t⟩
theorem c5377tll_closed : every (GhostNGram.checkLocal c5377M c5377S 2) c5377tll.values = true := by
  decide +kernel
theorem c5377tlr_closed : every (GhostNGram.checkLocal c5377M c5377S 2) c5377tlr.values = true := by
  decide +kernel
theorem c5377tl_closed : every (GhostNGram.checkLocal c5377M c5377S 2) c5377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c5377tll c5377tlr (by decide +kernel) c5377tll_closed c5377tlr_closed
theorem c5377tr_closed : every (GhostNGram.checkLocal c5377M c5377S 2) c5377tr.values = true := by
  decide +kernel
theorem c5377t_closed : every (GhostNGram.checkLocal c5377M c5377S 2) c5377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c5377tl c5377tr (by decide +kernel) c5377tl_closed c5377tr_closed
noncomputable def c5377 : VerifiedNonhalting4 := ⟨c5377M,
  GhostNGram.check_neverHalts c5377M c5377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5377t_closed)⟩
noncomputable def c5378M : Machine 4 := unpackMachine4 21291847397
noncomputable def c5378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3fc7c320fc80f100c03ccf0c4cf1
noncomputable def c5378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc33333ffffef3f83fe3ffbc33
noncomputable def c5378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5378tl c5378tr
noncomputable def c5378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5378t⟩
theorem c5378tl_closed : every (GhostNGram.checkLocal c5378M c5378S 1) c5378tl.values = true := by
  decide +kernel
theorem c5378tr_closed : every (GhostNGram.checkLocal c5378M c5378S 1) c5378tr.values = true := by
  decide +kernel
theorem c5378t_closed : every (GhostNGram.checkLocal c5378M c5378S 1) c5378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5378tl c5378tr (by decide +kernel) c5378tl_closed c5378tr_closed
noncomputable def c5378 : VerifiedNonhalting4 := ⟨c5378M,
  GhostNGram.check_neverHalts c5378M c5378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5378t_closed)⟩
noncomputable def c5379M : Machine 4 := unpackMachine4 21314247397
noncomputable def c5379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f133c83cc00c00f03330fcc
noncomputable def c5379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f0ccfc3f0cfccff
noncomputable def c5379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5379tl c5379tr
noncomputable def c5379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5379t⟩
theorem c5379tl_closed : every (GhostNGram.checkLocal c5379M c5379S 1) c5379tl.values = true := by
  decide +kernel
theorem c5379tr_closed : every (GhostNGram.checkLocal c5379M c5379S 1) c5379tr.values = true := by
  decide +kernel
theorem c5379t_closed : every (GhostNGram.checkLocal c5379M c5379S 1) c5379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5379tl c5379tr (by decide +kernel) c5379tl_closed c5379tr_closed
noncomputable def c5379 : VerifiedNonhalting4 := ⟨c5379M,
  GhostNGram.check_neverHalts c5379M c5379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5379t_closed)⟩
noncomputable def c5380M : Machine 4 := unpackMachine4 21378247397
noncomputable def c5380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303c43f10fc83cc00c00f03330fcc
noncomputable def c5380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f3fcfc3f0cfccff
noncomputable def c5380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c5380tl c5380tr
noncomputable def c5380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5380t⟩
theorem c5380tl_closed : every (GhostNGram.checkLocal c5380M c5380S 1) c5380tl.values = true := by
  decide +kernel
theorem c5380tr_closed : every (GhostNGram.checkLocal c5380M c5380S 1) c5380tr.values = true := by
  decide +kernel
theorem c5380t_closed : every (GhostNGram.checkLocal c5380M c5380S 1) c5380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c5380tl c5380tr (by decide +kernel) c5380tl_closed c5380tr_closed
noncomputable def c5380 : VerifiedNonhalting4 := ⟨c5380M,
  GhostNGram.check_neverHalts c5380M c5380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5380t_closed)⟩
noncomputable def c5381M : Machine 4 := unpackMachine4 20488671437
noncomputable def c5381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc00c73fcf3f03fc3ff00fcc3f0c3c00c3c30f0f0cfc
noncomputable def c5381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ff00e3fcbff230ff0f20fcbccdc3c4ccd03cb3f2
noncomputable def c5381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5381tl c5381tr
noncomputable def c5381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5381t⟩
theorem c5381tl_closed : every (GhostNGram.checkLocal c5381M c5381S 1) c5381tl.values = true := by
  decide +kernel
theorem c5381tr_closed : every (GhostNGram.checkLocal c5381M c5381S 1) c5381tr.values = true := by
  decide +kernel
theorem c5381t_closed : every (GhostNGram.checkLocal c5381M c5381S 1) c5381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5381tl c5381tr (by decide +kernel) c5381tl_closed c5381tr_closed
noncomputable def c5381 : VerifiedNonhalting4 := ⟨c5381M,
  GhostNGram.check_neverHalts c5381M c5381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5381t_closed)⟩
noncomputable def c5382M : Machine 4 := unpackMachine4 20504671437
noncomputable def c5382tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc0ff30fcfcf00fc33f0c3cf0f3f3000c3c30f3c0f3c
noncomputable def c5382tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3730dfcc40f1c3c4331ccc4c313ff3ffcf0c4f31
noncomputable def c5382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c5382tll c5382tlr
noncomputable def c5382trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff233cbcf20fcbfcd03cbccdfc34ccd3f370f2
noncomputable def c5382trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fcf3ffcfcccef3380cec03b30ec338c3f
noncomputable def c5382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5382trl c5382trr
noncomputable def c5382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c5382tl c5382tr
noncomputable def c5382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c5382t⟩
theorem c5382tll_closed : every (GhostNGram.checkLocal c5382M c5382S 1) c5382tll.values = true := by
  decide +kernel
theorem c5382tlr_closed : every (GhostNGram.checkLocal c5382M c5382S 1) c5382tlr.values = true := by
  decide +kernel
theorem c5382tl_closed : every (GhostNGram.checkLocal c5382M c5382S 1) c5382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c5382tll c5382tlr (by decide +kernel) c5382tll_closed c5382tlr_closed
theorem c5382trl_closed : every (GhostNGram.checkLocal c5382M c5382S 1) c5382trl.values = true := by
  decide +kernel
theorem c5382trr_closed : every (GhostNGram.checkLocal c5382M c5382S 1) c5382trr.values = true := by
  decide +kernel
theorem c5382tr_closed : every (GhostNGram.checkLocal c5382M c5382S 1) c5382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5382trl c5382trr (by decide +kernel) c5382trl_closed c5382trr_closed
theorem c5382t_closed : every (GhostNGram.checkLocal c5382M c5382S 1) c5382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c5382tl c5382tr (by decide +kernel) c5382tl_closed c5382tr_closed
noncomputable def c5382 : VerifiedNonhalting4 := ⟨c5382M,
  GhostNGram.check_neverHalts c5382M c5382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5382t_closed)⟩
noncomputable def c5383M : Machine 4 := unpackMachine4 20482279437
noncomputable def c5383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f10ff0cfcf3f0ffcffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c5383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ff3ffccff03ff0ff0ffffcd0fc83cd3337ccd3f3703f
noncomputable def c5383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5383tl c5383tr
noncomputable def c5383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5383t⟩
theorem c5383tl_closed : every (GhostNGram.checkLocal c5383M c5383S 1) c5383tl.values = true := by
  decide +kernel
theorem c5383tr_closed : every (GhostNGram.checkLocal c5383M c5383S 1) c5383tr.values = true := by
  decide +kernel
theorem c5383t_closed : every (GhostNGram.checkLocal c5383M c5383S 1) c5383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5383tl c5383tr (by decide +kernel) c5383tl_closed c5383tr_closed
noncomputable def c5383 : VerifiedNonhalting4 := ⟨c5383M,
  GhostNGram.check_neverHalts c5383M c5383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5383t_closed)⟩
noncomputable def c5384M : Machine 4 := unpackMachine4 20482295437
noncomputable def c5384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c5384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff3f37fcd0fc8ccdf337ffc0ff0ffc03c43cd
noncomputable def c5384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c5384tl c5384tr
noncomputable def c5384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5384t⟩
theorem c5384tl_closed : every (GhostNGram.checkLocal c5384M c5384S 1) c5384tl.values = true := by
  decide +kernel
theorem c5384tr_closed : every (GhostNGram.checkLocal c5384M c5384S 1) c5384tr.values = true := by
  decide +kernel
theorem c5384t_closed : every (GhostNGram.checkLocal c5384M c5384S 1) c5384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c5384tl c5384tr (by decide +kernel) c5384tl_closed c5384tr_closed
noncomputable def c5384 : VerifiedNonhalting4 := ⟨c5384M,
  GhostNGram.check_neverHalts c5384M c5384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5384t_closed)⟩
noncomputable def c5385M : Machine 4 := unpackMachine4 20482303437
noncomputable def c5385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc4ffcfff3cfc03f0cfc0ff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c5385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fc3f2ff340f230ffccdfc34ccd0c3400d3037c0d3c34fcd
noncomputable def c5385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5385tl c5385tr
noncomputable def c5385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5385t⟩
theorem c5385tl_closed : every (GhostNGram.checkLocal c5385M c5385S 1) c5385tl.values = true := by
  decide +kernel
theorem c5385tr_closed : every (GhostNGram.checkLocal c5385M c5385S 1) c5385tr.values = true := by
  decide +kernel
theorem c5385t_closed : every (GhostNGram.checkLocal c5385M c5385S 1) c5385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5385tl c5385tr (by decide +kernel) c5385tl_closed c5385tr_closed
noncomputable def c5385 : VerifiedNonhalting4 := ⟨c5385M,
  GhostNGram.check_neverHalts c5385M c5385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5385t_closed)⟩
noncomputable def c5386M : Machine 4 := unpackMachine4 20485511437
noncomputable def c5386tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0c3cf0f00fcc3c03f000c3c3003c33f0
noncomputable def c5386tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ffcf3f03fccff3ffc
noncomputable def c5386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c5386tll c5386tlr
noncomputable def c5386trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330e3fcbff20c383f2ffc4ccdf3373f2
noncomputable def c5386trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcfcefc383cecf3bfce
noncomputable def c5386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c5386trl c5386trr
noncomputable def c5386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c5386tl c5386tr
noncomputable def c5386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5386t⟩
theorem c5386tll_closed : every (GhostNGram.checkLocal c5386M c5386S 1) c5386tll.values = true := by
  decide +kernel
theorem c5386tlr_closed : every (GhostNGram.checkLocal c5386M c5386S 1) c5386tlr.values = true := by
  decide +kernel
theorem c5386tl_closed : every (GhostNGram.checkLocal c5386M c5386S 1) c5386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c5386tll c5386tlr (by decide +kernel) c5386tll_closed c5386tlr_closed
theorem c5386trl_closed : every (GhostNGram.checkLocal c5386M c5386S 1) c5386trl.values = true := by
  decide +kernel
theorem c5386trr_closed : every (GhostNGram.checkLocal c5386M c5386S 1) c5386trr.values = true := by
  decide +kernel
theorem c5386tr_closed : every (GhostNGram.checkLocal c5386M c5386S 1) c5386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c5386trl c5386trr (by decide +kernel) c5386trl_closed c5386trr_closed
theorem c5386t_closed : every (GhostNGram.checkLocal c5386M c5386S 1) c5386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c5386tl c5386tr (by decide +kernel) c5386tl_closed c5386tr_closed
noncomputable def c5386 : VerifiedNonhalting4 := ⟨c5386M,
  GhostNGram.check_neverHalts c5386M c5386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5386t_closed)⟩
noncomputable def c5387M : Machine 4 := unpackMachine4 20488711437
noncomputable def c5387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4ffcfff00f133f3cfc00c3c30f0f03fc
noncomputable def c5387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3c3bf0e33ffff2f3343f23fc830e
noncomputable def c5387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5387tl c5387tr
noncomputable def c5387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5387t⟩
theorem c5387tl_closed : every (GhostNGram.checkLocal c5387M c5387S 1) c5387tl.values = true := by
  decide +kernel
theorem c5387tr_closed : every (GhostNGram.checkLocal c5387M c5387S 1) c5387tr.values = true := by
  decide +kernel
theorem c5387t_closed : every (GhostNGram.checkLocal c5387M c5387S 1) c5387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5387tl c5387tr (by decide +kernel) c5387tl_closed c5387tr_closed
noncomputable def c5387 : VerifiedNonhalting4 := ⟨c5387M,
  GhostNGram.check_neverHalts c5387M c5387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5387t_closed)⟩
noncomputable def c5388M : Machine 4 := unpackMachine4 20491911437
noncomputable def c5388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13ff03fccff3ffc33f00fcc3f0c3c00c3c30f0f3cfc
noncomputable def c5388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffc3b30e3c38c3fffcb3f23fcb0f2f3340f20fc830e
noncomputable def c5388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5388tl c5388tr
noncomputable def c5388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5388t⟩
theorem c5388tl_closed : every (GhostNGram.checkLocal c5388M c5388S 1) c5388tl.values = true := by
  decide +kernel
theorem c5388tr_closed : every (GhostNGram.checkLocal c5388M c5388S 1) c5388tr.values = true := by
  decide +kernel
theorem c5388t_closed : every (GhostNGram.checkLocal c5388M c5388S 1) c5388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5388tl c5388tr (by decide +kernel) c5388tl_closed c5388tr_closed
noncomputable def c5388 : VerifiedNonhalting4 := ⟨c5388M,
  GhostNGram.check_neverHalts c5388M c5388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5388t_closed)⟩
noncomputable def c5389M : Machine 4 := unpackMachine4 20520711437
noncomputable def c5389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c4cfc00c3c30f0f03fc
noncomputable def c5389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcffefffbf3e0fc833e3cf83fe
noncomputable def c5389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5389tl c5389tr
noncomputable def c5389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5389t⟩
theorem c5389tl_closed : every (GhostNGram.checkLocal c5389M c5389S 1) c5389tl.values = true := by
  decide +kernel
theorem c5389tr_closed : every (GhostNGram.checkLocal c5389M c5389S 1) c5389tr.values = true := by
  decide +kernel
theorem c5389t_closed : every (GhostNGram.checkLocal c5389M c5389S 1) c5389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5389tl c5389tr (by decide +kernel) c5389tl_closed c5389tr_closed
noncomputable def c5389 : VerifiedNonhalting4 := ⟨c5389M,
  GhostNGram.check_neverHalts c5389M c5389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5389t_closed)⟩
noncomputable def c5390M : Machine 4 := unpackMachine4 20523911437
noncomputable def c5390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343fc03c4cfc00c3c30f0f3cfc
noncomputable def c5390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fff3ef0fc33e33cbcf20fc8f3e
noncomputable def c5390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5390tl c5390tr
noncomputable def c5390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5390t⟩
theorem c5390tl_closed : every (GhostNGram.checkLocal c5390M c5390S 1) c5390tl.values = true := by
  decide +kernel
theorem c5390tr_closed : every (GhostNGram.checkLocal c5390M c5390S 1) c5390tr.values = true := by
  decide +kernel
theorem c5390t_closed : every (GhostNGram.checkLocal c5390M c5390S 1) c5390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5390tl c5390tr (by decide +kernel) c5390tl_closed c5390tr_closed
noncomputable def c5390 : VerifiedNonhalting4 := ⟨c5390M,
  GhostNGram.check_neverHalts c5390M c5390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5390t_closed)⟩
noncomputable def c5391M : Machine 4 := unpackMachine4 20533511437
noncomputable def c5391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c5391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcf3e0fc833efcfbccd3f343f1fff00f13337fcd
noncomputable def c5391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c5391tl c5391tr
noncomputable def c5391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5391t⟩
theorem c5391tl_closed : every (GhostNGram.checkLocal c5391M c5391S 1) c5391tl.values = true := by
  decide +kernel
theorem c5391tr_closed : every (GhostNGram.checkLocal c5391M c5391S 1) c5391tr.values = true := by
  decide +kernel
theorem c5391t_closed : every (GhostNGram.checkLocal c5391M c5391S 1) c5391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c5391tl c5391tr (by decide +kernel) c5391tl_closed c5391tr_closed
noncomputable def c5391 : VerifiedNonhalting4 := ⟨c5391M,
  GhostNGram.check_neverHalts c5391M c5391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5391t_closed)⟩
noncomputable def c5392M : Machine 4 := unpackMachine4 20539911437
noncomputable def c5392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c5392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337ffc03c43fc03f0cfcf3f0ffc
noncomputable def c5392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c5392tll c5392tlr
noncomputable def c5392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcf83f23f37fcd03c833e
noncomputable def c5392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33ffffef3f83fe3ff8c3f
noncomputable def c5392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5392trl c5392trr
noncomputable def c5392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5392tl c5392tr
noncomputable def c5392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5392t⟩
theorem c5392tll_closed : every (GhostNGram.checkLocal c5392M c5392S 1) c5392tll.values = true := by
  decide +kernel
theorem c5392tlr_closed : every (GhostNGram.checkLocal c5392M c5392S 1) c5392tlr.values = true := by
  decide +kernel
theorem c5392tl_closed : every (GhostNGram.checkLocal c5392M c5392S 1) c5392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c5392tll c5392tlr (by decide +kernel) c5392tll_closed c5392tlr_closed
theorem c5392trl_closed : every (GhostNGram.checkLocal c5392M c5392S 1) c5392trl.values = true := by
  decide +kernel
theorem c5392trr_closed : every (GhostNGram.checkLocal c5392M c5392S 1) c5392trr.values = true := by
  decide +kernel
theorem c5392tr_closed : every (GhostNGram.checkLocal c5392M c5392S 1) c5392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5392trl c5392trr (by decide +kernel) c5392trl_closed c5392trr_closed
theorem c5392t_closed : every (GhostNGram.checkLocal c5392M c5392S 1) c5392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5392tl c5392tr (by decide +kernel) c5392tl_closed c5392tr_closed
noncomputable def c5392 : VerifiedNonhalting4 := ⟨c5392M,
  GhostNGram.check_neverHalts c5392M c5392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5392t_closed)⟩
noncomputable def c5393M : Machine 4 := unpackMachine4 20543111437
noncomputable def c5393tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccf0ff3c3c0f3f03c3ccf003f0fcfc3f0f0000c3f030ff3c3fff0
noncomputable def c5393tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff03ffc0cff0f3fcfcff0fcfcff3f3f0fc0c3f0f0fc0f3f003fc
noncomputable def c5393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261948) c5393tll c5393tlr
noncomputable def c5393trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc8333e3ff37ffcd00fcbf0cd3cf340ff1ffff000f13c337f3cd
noncomputable def c5393trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc3cff3f3fffcffffcf830fffccf83f3e3fcf80cff
noncomputable def c5393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c5393trl c5393trr
noncomputable def c5393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c5393tl c5393tr
noncomputable def c5393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c5393t⟩
theorem c5393tll_closed : every (GhostNGram.checkLocal c5393M c5393S 2) c5393tll.values = true := by
  decide +kernel
theorem c5393tlr_closed : every (GhostNGram.checkLocal c5393M c5393S 2) c5393tlr.values = true := by
  decide +kernel
theorem c5393tl_closed : every (GhostNGram.checkLocal c5393M c5393S 2) c5393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261948) c5393tll c5393tlr (by decide +kernel) c5393tll_closed c5393tlr_closed
theorem c5393trl_closed : every (GhostNGram.checkLocal c5393M c5393S 2) c5393trl.values = true := by
  decide +kernel
theorem c5393trr_closed : every (GhostNGram.checkLocal c5393M c5393S 2) c5393trr.values = true := by
  decide +kernel
theorem c5393tr_closed : every (GhostNGram.checkLocal c5393M c5393S 2) c5393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c5393trl c5393trr (by decide +kernel) c5393trl_closed c5393trr_closed
theorem c5393t_closed : every (GhostNGram.checkLocal c5393M c5393S 2) c5393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c5393tl c5393tr (by decide +kernel) c5393tl_closed c5393tr_closed
noncomputable def c5393 : VerifiedNonhalting4 := ⟨c5393M,
  GhostNGram.check_neverHalts c5393M c5393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5393t_closed)⟩
noncomputable def c5394M : Machine 4 := unpackMachine4 20482319437
noncomputable def c5394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c5394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcf3f0fc833ffcffccd3f343f1fff00f13337fcd
noncomputable def c5394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c5394tl c5394tr
noncomputable def c5394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5394t⟩
theorem c5394tl_closed : every (GhostNGram.checkLocal c5394M c5394S 1) c5394tl.values = true := by
  decide +kernel
theorem c5394tr_closed : every (GhostNGram.checkLocal c5394M c5394S 1) c5394tr.values = true := by
  decide +kernel
theorem c5394t_closed : every (GhostNGram.checkLocal c5394M c5394S 1) c5394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c5394tl c5394tr (by decide +kernel) c5394tl_closed c5394tr_closed
noncomputable def c5394 : VerifiedNonhalting4 := ⟨c5394M,
  GhostNGram.check_neverHalts c5394M c5394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5394t_closed)⟩
noncomputable def c5395M : Machine 4 := unpackMachine4 20511143437
noncomputable def c5395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c5395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fff3c31fcc43fc03f0cfcf3f0ffc
noncomputable def c5395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c5395tll c5395tlr
noncomputable def c5395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3f4ffdfff7f3d0fc7ff1f0f4cfd
noncomputable def c5395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffff3f33fc33ff338fceff38f3f
noncomputable def c5395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c5395trl c5395trr
noncomputable def c5395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c5395tl c5395tr
noncomputable def c5395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5395t⟩
theorem c5395tll_closed : every (GhostNGram.checkLocal c5395M c5395S 1) c5395tll.values = true := by
  decide +kernel
theorem c5395tlr_closed : every (GhostNGram.checkLocal c5395M c5395S 1) c5395tlr.values = true := by
  decide +kernel
theorem c5395tl_closed : every (GhostNGram.checkLocal c5395M c5395S 1) c5395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c5395tll c5395tlr (by decide +kernel) c5395tll_closed c5395tlr_closed
theorem c5395trl_closed : every (GhostNGram.checkLocal c5395M c5395S 1) c5395trl.values = true := by
  decide +kernel
theorem c5395trr_closed : every (GhostNGram.checkLocal c5395M c5395S 1) c5395trr.values = true := by
  decide +kernel
theorem c5395tr_closed : every (GhostNGram.checkLocal c5395M c5395S 1) c5395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c5395trl c5395trr (by decide +kernel) c5395trl_closed c5395trr_closed
theorem c5395t_closed : every (GhostNGram.checkLocal c5395M c5395S 1) c5395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c5395tl c5395tr (by decide +kernel) c5395tl_closed c5395tr_closed
noncomputable def c5395 : VerifiedNonhalting4 := ⟨c5395M,
  GhostNGram.check_neverHalts c5395M c5395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5395t_closed)⟩
noncomputable def c5396M : Machine 4 := unpackMachine4 20543143437
noncomputable def c5396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c5396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcfff0fc8cfef0f4cfdf3f7cfe
noncomputable def c5396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5396tl c5396tr
noncomputable def c5396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5396t⟩
theorem c5396tl_closed : every (GhostNGram.checkLocal c5396M c5396S 1) c5396tl.values = true := by
  decide +kernel
theorem c5396tr_closed : every (GhostNGram.checkLocal c5396M c5396S 1) c5396tr.values = true := by
  decide +kernel
theorem c5396t_closed : every (GhostNGram.checkLocal c5396M c5396S 1) c5396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5396tl c5396tr (by decide +kernel) c5396tl_closed c5396tr_closed
noncomputable def c5396 : VerifiedNonhalting4 := ⟨c5396M,
  GhostNGram.check_neverHalts c5396M c5396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5396t_closed)⟩
noncomputable def c5397M : Machine 4 := unpackMachine4 20488751437
noncomputable def c5397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc0ef0ffcf2f3f4cf20fc80f10ff303133f0030f0c3c3cf3f0cfd
noncomputable def c5397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5397t⟩
theorem c5397t_closed : every (GhostNGram.checkLocal c5397M c5397S 1) c5397t.values = true := by
  decide +kernel
noncomputable def c5397 : VerifiedNonhalting4 := ⟨c5397M,
  GhostNGram.check_neverHalts c5397M c5397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5397t_closed)⟩
noncomputable def c5398M : Machine 4 := unpackMachine4 20511151437
noncomputable def c5398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc3ff0fc3f233f7cfdf0383fc33f3cfcf0f0030f0c0c3c03f00f1
noncomputable def c5398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5398t⟩
theorem c5398t_closed : every (GhostNGram.checkLocal c5398M c5398S 1) c5398t.values = true := by
  decide +kernel
noncomputable def c5398 : VerifiedNonhalting4 := ⟨c5398M,
  GhostNGram.check_neverHalts c5398M c5398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5398t_closed)⟩
noncomputable def c5399M : Machine 4 := unpackMachine4 20543151437
noncomputable def c5399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0f8cfff3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c5399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5399t⟩
theorem c5399t_closed : every (GhostNGram.checkLocal c5399M c5399S 1) c5399t.values = true := by
  decide +kernel
noncomputable def c5399 : VerifiedNonhalting4 := ⟨c5399M,
  GhostNGram.check_neverHalts c5399M c5399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5399t_closed)⟩
noncomputable def c5400M : Machine 4 := unpackMachine4 20482375437
noncomputable def c5400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f233fccfdfff00f1f3f7cfc0ff3c3c00c3c3033f0ffc
noncomputable def c5400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5400t⟩
theorem c5400t_closed : every (GhostNGram.checkLocal c5400M c5400S 1) c5400t.values = true := by
  decide +kernel
noncomputable def c5400 : VerifiedNonhalting4 := ⟨c5400M,
  GhostNGram.check_neverHalts c5400M c5400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5400t_closed)⟩
noncomputable def c5401M : Machine 4 := unpackMachine4 20482383437
noncomputable def c5401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c5401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f233fcffd33f7cfd0ff7ffd
noncomputable def c5401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5401tl c5401tr
noncomputable def c5401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5401t⟩
theorem c5401tl_closed : every (GhostNGram.checkLocal c5401M c5401S 1) c5401tl.values = true := by
  decide +kernel
theorem c5401tr_closed : every (GhostNGram.checkLocal c5401M c5401S 1) c5401tr.values = true := by
  decide +kernel
theorem c5401t_closed : every (GhostNGram.checkLocal c5401M c5401S 1) c5401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5401tl c5401tr (by decide +kernel) c5401tl_closed c5401tr_closed
noncomputable def c5401 : VerifiedNonhalting4 := ⟨c5401M,
  GhostNGram.check_neverHalts c5401M c5401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5401t_closed)⟩
noncomputable def c5402M : Machine 4 := unpackMachine4 20543191437
noncomputable def c5402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfffc03ff03ffc3cff003fc0cff3f3fc3c3f3f03c0c3f00ff0000c3f0303c0f3f0fc
noncomputable def c5402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcffff0cffff3fe0c3fc0fff0cff803f203fc8f0fd003c40ff1fc3f4f3fe
noncomputable def c5402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c5402tl c5402tr
noncomputable def c5402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c5402t⟩
theorem c5402tl_closed : every (GhostNGram.checkLocal c5402M c5402S 2) c5402tl.values = true := by
  decide +kernel
theorem c5402tr_closed : every (GhostNGram.checkLocal c5402M c5402S 2) c5402tr.values = true := by
  decide +kernel
theorem c5402t_closed : every (GhostNGram.checkLocal c5402M c5402S 2) c5402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c5402tl c5402tr (by decide +kernel) c5402tl_closed c5402tr_closed
noncomputable def c5402 : VerifiedNonhalting4 := ⟨c5402M,
  GhostNGram.check_neverHalts c5402M c5402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5402t_closed)⟩
noncomputable def c5403M : Machine 4 := unpackMachine4 20482399437
noncomputable def c5403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c5403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3f20fc4cfdf3f4cff
noncomputable def c5403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5403tl c5403tr
noncomputable def c5403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5403t⟩
theorem c5403tl_closed : every (GhostNGram.checkLocal c5403M c5403S 1) c5403tl.values = true := by
  decide +kernel
theorem c5403tr_closed : every (GhostNGram.checkLocal c5403M c5403S 1) c5403tr.values = true := by
  decide +kernel
theorem c5403t_closed : every (GhostNGram.checkLocal c5403M c5403S 1) c5403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5403tl c5403tr (by decide +kernel) c5403tl_closed c5403tr_closed
noncomputable def c5403 : VerifiedNonhalting4 := ⟨c5403M,
  GhostNGram.check_neverHalts c5403M c5403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5403t_closed)⟩
noncomputable def c5404M : Machine 4 := unpackMachine4 20485471457
noncomputable def c5404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff00e33fcff20fcb3f2ffc8ccd03c70f13ff00300ff33fcfff3ccd
noncomputable def c5404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5404t⟩
theorem c5404t_closed : every (GhostNGram.checkLocal c5404M c5404S 1) c5404t.values = true := by
  decide +kernel
noncomputable def c5404 : VerifiedNonhalting4 := ⟨c5404M,
  GhostNGram.check_neverHalts c5404M c5404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5404t_closed)⟩
noncomputable def c5405M : Machine 4 := unpackMachine4 20501471457
noncomputable def c5405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f2003b00e03c40cd00c0c300ff0ccd
noncomputable def c5405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5405t⟩
theorem c5405t_closed : every (GhostNGram.checkLocal c5405M c5405S 1) c5405t.values = true := by
  decide +kernel
noncomputable def c5405 : VerifiedNonhalting4 := ⟨c5405M,
  GhostNGram.check_neverHalts c5405M c5405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5405t_closed)⟩
noncomputable def c5406M : Machine 4 := unpackMachine4 20517471457
noncomputable def c5406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdcff0ffc00c0c300ff3ffc
noncomputable def c5406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff00fb03e33fcff2f3343f2cfcbff2
noncomputable def c5406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5406tl c5406tr
noncomputable def c5406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5406t⟩
theorem c5406tl_closed : every (GhostNGram.checkLocal c5406M c5406S 1) c5406tl.values = true := by
  decide +kernel
theorem c5406tr_closed : every (GhostNGram.checkLocal c5406M c5406S 1) c5406tr.values = true := by
  decide +kernel
theorem c5406t_closed : every (GhostNGram.checkLocal c5406M c5406S 1) c5406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5406tl c5406tr (by decide +kernel) c5406tl_closed c5406tr_closed
noncomputable def c5406 : VerifiedNonhalting4 := ⟨c5406M,
  GhostNGram.check_neverHalts c5406M c5406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5406t_closed)⟩
noncomputable def c5407M : Machine 4 := unpackMachine4 20533471457
noncomputable def c5407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c43f13334ff000c0cf00fc03fc
noncomputable def c5407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fff3fe33ff0fe0fcb03e03f83fe
noncomputable def c5407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5407tl c5407tr
noncomputable def c5407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5407t⟩
theorem c5407tl_closed : every (GhostNGram.checkLocal c5407M c5407S 1) c5407tl.values = true := by
  decide +kernel
theorem c5407tr_closed : every (GhostNGram.checkLocal c5407M c5407S 1) c5407tr.values = true := by
  decide +kernel
theorem c5407t_closed : every (GhostNGram.checkLocal c5407M c5407S 1) c5407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5407tl c5407tr (by decide +kernel) c5407tl_closed c5407tr_closed
noncomputable def c5407 : VerifiedNonhalting4 := ⟨c5407M,
  GhostNGram.check_neverHalts c5407M c5407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5407t_closed)⟩
noncomputable def c5408M : Machine 4 := unpackMachine4 20536671457
noncomputable def c5408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffcff8cffc3f83f2c0f83fe33343f13fc40f100c03fc33c4fcd
noncomputable def c5408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5408t⟩
theorem c5408t_closed : every (GhostNGram.checkLocal c5408M c5408S 1) c5408t.values = true := by
  decide +kernel
noncomputable def c5408 : VerifiedNonhalting4 := ⟨c5408M,
  GhostNGram.check_neverHalts c5408M c5408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5408t_closed)⟩
noncomputable def c5409M : Machine 4 := unpackMachine4 20482279457
noncomputable def c5409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c43f13334ff000c0cf00fc03fc
noncomputable def c5409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3ffcfff0ff0fcb03f03fccff
noncomputable def c5409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5409tl c5409tr
noncomputable def c5409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5409t⟩
theorem c5409tl_closed : every (GhostNGram.checkLocal c5409M c5409S 1) c5409tl.values = true := by
  decide +kernel
theorem c5409tr_closed : every (GhostNGram.checkLocal c5409M c5409S 1) c5409tr.values = true := by
  decide +kernel
theorem c5409t_closed : every (GhostNGram.checkLocal c5409M c5409S 1) c5409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5409tl c5409tr (by decide +kernel) c5409tl_closed c5409tr_closed
noncomputable def c5409 : VerifiedNonhalting4 := ⟨c5409M,
  GhostNGram.check_neverHalts c5409M c5409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5409t_closed)⟩
noncomputable def c5410M : Machine 4 := unpackMachine4 20511135457
noncomputable def c5410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c5410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1f3c7c31f3f03fcfff3f31
noncomputable def c5410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c5410tll c5410tlr
noncomputable def c5410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3f4ffdfff7f3d30f7c3d3cf4cfd
noncomputable def c5410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffff3f33fc33ff338fceff38f3f
noncomputable def c5410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c5410trl c5410trr
noncomputable def c5410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c5410tl c5410tr
noncomputable def c5410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5410t⟩
theorem c5410tll_closed : every (GhostNGram.checkLocal c5410M c5410S 1) c5410tll.values = true := by
  decide +kernel
theorem c5410tlr_closed : every (GhostNGram.checkLocal c5410M c5410S 1) c5410tlr.values = true := by
  decide +kernel
theorem c5410tl_closed : every (GhostNGram.checkLocal c5410M c5410S 1) c5410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c5410tll c5410tlr (by decide +kernel) c5410tll_closed c5410tlr_closed
theorem c5410trl_closed : every (GhostNGram.checkLocal c5410M c5410S 1) c5410trl.values = true := by
  decide +kernel
theorem c5410trr_closed : every (GhostNGram.checkLocal c5410M c5410S 1) c5410trr.values = true := by
  decide +kernel
theorem c5410tr_closed : every (GhostNGram.checkLocal c5410M c5410S 1) c5410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c5410trl c5410trr (by decide +kernel) c5410trl_closed c5410trr_closed
theorem c5410t_closed : every (GhostNGram.checkLocal c5410M c5410S 1) c5410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c5410tl c5410tr (by decide +kernel) c5410tl_closed c5410tr_closed
noncomputable def c5410 : VerifiedNonhalting4 := ⟨c5410M,
  GhostNGram.check_neverHalts c5410M c5410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5410t_closed)⟩
noncomputable def c5411M : Machine 4 := unpackMachine4 20543135457
noncomputable def c5411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff3c31f0f3cfc00c3c300fc03fc
noncomputable def c5411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcfe33fc3fffff43f233f7cfd3ff4cfe
noncomputable def c5411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c5411tl c5411tr
noncomputable def c5411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5411t⟩
theorem c5411tl_closed : every (GhostNGram.checkLocal c5411M c5411S 1) c5411tl.values = true := by
  decide +kernel
theorem c5411tr_closed : every (GhostNGram.checkLocal c5411M c5411S 1) c5411tr.values = true := by
  decide +kernel
theorem c5411t_closed : every (GhostNGram.checkLocal c5411M c5411S 1) c5411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c5411tl c5411tr (by decide +kernel) c5411tl_closed c5411tr_closed
noncomputable def c5411 : VerifiedNonhalting4 := ⟨c5411M,
  GhostNGram.check_neverHalts c5411M c5411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5411t_closed)⟩
noncomputable def c5412M : Machine 4 := unpackMachine4 20511143457
noncomputable def c5412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d30f7c3d0fc40f1f3c7ff1f0c7cfc0ff00fc00c00f033f3f31
noncomputable def c5412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfffce0cfff3ff3383f23338ffd33f7cfdfff4fce
noncomputable def c5412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c5412tl c5412tr
noncomputable def c5412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5412t⟩
theorem c5412tl_closed : every (GhostNGram.checkLocal c5412M c5412S 1) c5412tl.values = true := by
  decide +kernel
theorem c5412tr_closed : every (GhostNGram.checkLocal c5412M c5412S 1) c5412tr.values = true := by
  decide +kernel
theorem c5412t_closed : every (GhostNGram.checkLocal c5412M c5412S 1) c5412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c5412tl c5412tr (by decide +kernel) c5412tl_closed c5412tr_closed
noncomputable def c5412 : VerifiedNonhalting4 := ⟨c5412M,
  GhostNGram.check_neverHalts c5412M c5412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5412t_closed)⟩
noncomputable def c5413M : Machine 4 := unpackMachine4 20543143457
noncomputable def c5413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc7c3d3ff3ffc00c03f00ff3c31
noncomputable def c5413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3ffccfe3ff7ffd0fcbcfe
noncomputable def c5413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5413tl c5413tr
noncomputable def c5413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5413t⟩
theorem c5413tl_closed : every (GhostNGram.checkLocal c5413M c5413S 1) c5413tl.values = true := by
  decide +kernel
theorem c5413tr_closed : every (GhostNGram.checkLocal c5413M c5413S 1) c5413tr.values = true := by
  decide +kernel
theorem c5413t_closed : every (GhostNGram.checkLocal c5413M c5413S 1) c5413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5413tl c5413tr (by decide +kernel) c5413tl_closed c5413tr_closed
noncomputable def c5413 : VerifiedNonhalting4 := ⟨c5413M,
  GhostNGram.check_neverHalts c5413M c5413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5413t_closed)⟩
noncomputable def c5414M : Machine 4 := unpackMachine4 20501551457
noncomputable def c5414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4ff1fcc40f133c4f3c0ff0c3c00c03300cf3c31
noncomputable def c5414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0f38fceff3bf0e33383f233f4ffdf03bcce
noncomputable def c5414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c5414tl c5414tr
noncomputable def c5414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5414t⟩
theorem c5414tl_closed : every (GhostNGram.checkLocal c5414M c5414S 1) c5414tl.values = true := by
  decide +kernel
theorem c5414tr_closed : every (GhostNGram.checkLocal c5414M c5414S 1) c5414tr.values = true := by
  decide +kernel
theorem c5414t_closed : every (GhostNGram.checkLocal c5414M c5414S 1) c5414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c5414tl c5414tr (by decide +kernel) c5414tl_closed c5414tr_closed
noncomputable def c5414 : VerifiedNonhalting4 := ⟨c5414M,
  GhostNGram.check_neverHalts c5414M c5414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5414t_closed)⟩
noncomputable def c5415M : Machine 4 := unpackMachine4 20517551457
noncomputable def c5415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff3f43f2f0f80f100c3c300ff0cfd
noncomputable def c5415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5415t⟩
theorem c5415t_closed : every (GhostNGram.checkLocal c5415M c5415S 1) c5415t.values = true := by
  decide +kernel
noncomputable def c5415 : VerifiedNonhalting4 := ⟨c5415M,
  GhostNGram.check_neverHalts c5415M c5415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5415t_closed)⟩
noncomputable def c5416M : Machine 4 := unpackMachine4 20536751457
noncomputable def c5416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c40300ff0cfd
noncomputable def c5416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5416t⟩
theorem c5416t_closed : every (GhostNGram.checkLocal c5416M c5416S 1) c5416t.values = true := by
  decide +kernel
noncomputable def c5416 : VerifiedNonhalting4 := ⟨c5416M,
  GhostNGram.check_neverHalts c5416M c5416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5416t_closed)⟩
noncomputable def c5417M : Machine 4 := unpackMachine4 20539951457
noncomputable def c5417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ffbcfe0ffbffef0f8ffd0fc80f100c03fc33f4cfe
noncomputable def c5417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5417t⟩
theorem c5417t_closed : every (GhostNGram.checkLocal c5417M c5417S 1) c5417t.values = true := by
  decide +kernel
noncomputable def c5417 : VerifiedNonhalting4 := ⟨c5417M,
  GhostNGram.check_neverHalts c5417M c5417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5417t_closed)⟩
noncomputable def c5418M : Machine 4 := unpackMachine4 20543151457
noncomputable def c5418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c40300ff0cfd
noncomputable def c5418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5418t⟩
theorem c5418t_closed : every (GhostNGram.checkLocal c5418M c5418S 1) c5418t.values = true := by
  decide +kernel
noncomputable def c5418 : VerifiedNonhalting4 := ⟨c5418M,
  GhostNGram.check_neverHalts c5418M c5418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5418t_closed)⟩
noncomputable def c5419M : Machine 4 := unpackMachine4 20674359457
noncomputable def c5419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7ffc03c70f10ff33fc00c0cfcf3f0ffc
noncomputable def c5419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccff3fcbff2c0c83f2cfc8c03
noncomputable def c5419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5419tl c5419tr
noncomputable def c5419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5419t⟩
theorem c5419tl_closed : every (GhostNGram.checkLocal c5419M c5419S 1) c5419tl.values = true := by
  decide +kernel
theorem c5419tr_closed : every (GhostNGram.checkLocal c5419M c5419S 1) c5419tr.values = true := by
  decide +kernel
theorem c5419t_closed : every (GhostNGram.checkLocal c5419M c5419S 1) c5419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5419tl c5419tr (by decide +kernel) c5419tl_closed c5419tr_closed
noncomputable def c5419 : VerifiedNonhalting4 := ⟨c5419M,
  GhostNGram.check_neverHalts c5419M c5419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5419t_closed)⟩
noncomputable def c5420M : Machine 4 := unpackMachine4 20738359457
noncomputable def c5420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7ffc03c70f10ff33fc00c0cfcf3f0ffc
noncomputable def c5420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccffffc80030fcb3f23fcb003
noncomputable def c5420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5420tl c5420tr
noncomputable def c5420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5420t⟩
theorem c5420tl_closed : every (GhostNGram.checkLocal c5420M c5420S 1) c5420tl.values = true := by
  decide +kernel
theorem c5420tr_closed : every (GhostNGram.checkLocal c5420M c5420S 1) c5420tr.values = true := by
  decide +kernel
theorem c5420t_closed : every (GhostNGram.checkLocal c5420M c5420S 1) c5420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5420tl c5420tr (by decide +kernel) c5420tl_closed c5420tr_closed
noncomputable def c5420 : VerifiedNonhalting4 := ⟨c5420M,
  GhostNGram.check_neverHalts c5420M c5420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5420t_closed)⟩
noncomputable def c5421M : Machine 4 := unpackMachine4 21058359457
noncomputable def c5421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff00ccfd0fc8c3f30f43fc03c4cfc00c00fcf3f3c3d
noncomputable def c5421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5421t⟩
theorem c5421t_closed : every (GhostNGram.checkLocal c5421M c5421S 1) c5421t.values = true := by
  decide +kernel
noncomputable def c5421 : VerifiedNonhalting4 := ⟨c5421M,
  GhostNGram.check_neverHalts c5421M c5421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5421t_closed)⟩
noncomputable def c5422M : Machine 4 := unpackMachine4 21186359457
noncomputable def c5422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc3f233f7cfdf0cc3fc03c4cfc00c3c30f3f3c3d
noncomputable def c5422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5422t⟩
theorem c5422t_closed : every (GhostNGram.checkLocal c5422M c5422S 1) c5422t.values = true := by
  decide +kernel
noncomputable def c5422 : VerifiedNonhalting4 := ⟨c5422M,
  GhostNGram.check_neverHalts c5422M c5422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5422t_closed)⟩
noncomputable def c5423M : Machine 4 := unpackMachine4 21314359457
noncomputable def c5423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff0c83f2f0cc0f1f0f7cfc00c0cfc0ff0cfd
noncomputable def c5423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5423t⟩
theorem c5423t_closed : every (GhostNGram.checkLocal c5423M c5423S 1) c5423t.values = true := by
  decide +kernel
noncomputable def c5423 : VerifiedNonhalting4 := ⟨c5423M,
  GhostNGram.check_neverHalts c5423M c5423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5423t_closed)⟩
noncomputable def c5424M : Machine 4 := unpackMachine4 21698359457
noncomputable def c5424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff0fc8cfdf3f7c3303c4ffcfff3cfc00c0cfc0ff3c3d
noncomputable def c5424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5424t⟩
theorem c5424t_closed : every (GhostNGram.checkLocal c5424M c5424S 1) c5424t.values = true := by
  decide +kernel
noncomputable def c5424 : VerifiedNonhalting4 := ⟨c5424M,
  GhostNGram.check_neverHalts c5424M c5424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5424t_closed)⟩
noncomputable def c5425M : Machine 4 := unpackMachine4 20613447477
noncomputable def c5425tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f00fc00c3030c0f30fc
noncomputable def c5425tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cf1f3c40f13ff3ffcc0c70f1
noncomputable def c5425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c5425tll c5425tlr
noncomputable def c5425trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338c0ef038ff2f3c83f2cfcbff2
noncomputable def c5425trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fffce0f3b3ce3f3bc03
noncomputable def c5425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c5425trl c5425trr
noncomputable def c5425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c5425tl c5425tr
noncomputable def c5425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5425t⟩
theorem c5425tll_closed : every (GhostNGram.checkLocal c5425M c5425S 1) c5425tll.values = true := by
  decide +kernel
theorem c5425tlr_closed : every (GhostNGram.checkLocal c5425M c5425S 1) c5425tlr.values = true := by
  decide +kernel
theorem c5425tl_closed : every (GhostNGram.checkLocal c5425M c5425S 1) c5425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c5425tll c5425tlr (by decide +kernel) c5425tll_closed c5425tlr_closed
theorem c5425trl_closed : every (GhostNGram.checkLocal c5425M c5425S 1) c5425trl.values = true := by
  decide +kernel
theorem c5425trr_closed : every (GhostNGram.checkLocal c5425M c5425S 1) c5425trr.values = true := by
  decide +kernel
theorem c5425tr_closed : every (GhostNGram.checkLocal c5425M c5425S 1) c5425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c5425trl c5425trr (by decide +kernel) c5425trl_closed c5425trr_closed
theorem c5425t_closed : every (GhostNGram.checkLocal c5425M c5425S 1) c5425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c5425tl c5425tr (by decide +kernel) c5425tl_closed c5425tr_closed
noncomputable def c5425 : VerifiedNonhalting4 := ⟨c5425M,
  GhostNGram.check_neverHalts c5425M c5425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5425t_closed)⟩
noncomputable def c5426M : Machine 4 := unpackMachine4 20741447477
noncomputable def c5426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f1c3c4c32cff0ffc00c303c0ff3ffc
noncomputable def c5426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc00fc0333ffcce3fcbff23338003
noncomputable def c5426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5426tl c5426tr
noncomputable def c5426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5426t⟩
theorem c5426tl_closed : every (GhostNGram.checkLocal c5426M c5426S 1) c5426tl.values = true := by
  decide +kernel
theorem c5426tr_closed : every (GhostNGram.checkLocal c5426M c5426S 1) c5426tr.values = true := by
  decide +kernel
theorem c5426t_closed : every (GhostNGram.checkLocal c5426M c5426S 1) c5426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5426tl c5426tr (by decide +kernel) c5426tl_closed c5426tr_closed
noncomputable def c5426 : VerifiedNonhalting4 := ⟨c5426M,
  GhostNGram.check_neverHalts c5426M c5426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5426t_closed)⟩
noncomputable def c5427M : Machine 4 := unpackMachine4 21061447477
noncomputable def c5427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8cf1f3c40f13ff3ffcc3c43fc33f3cfc03f0030c0c303cc3f33fc
noncomputable def c5427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffc033f3bfce30fc3ce333bcce303b3f23fcbff2f03b3ce
noncomputable def c5427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5427tl c5427tr
noncomputable def c5427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5427t⟩
theorem c5427tl_closed : every (GhostNGram.checkLocal c5427M c5427S 1) c5427tl.values = true := by
  decide +kernel
theorem c5427tr_closed : every (GhostNGram.checkLocal c5427M c5427S 1) c5427tr.values = true := by
  decide +kernel
theorem c5427t_closed : every (GhostNGram.checkLocal c5427M c5427S 1) c5427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5427tl c5427tr (by decide +kernel) c5427tl_closed c5427tr_closed
noncomputable def c5427 : VerifiedNonhalting4 := ⟨c5427M,
  GhostNGram.check_neverHalts c5427M c5427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5427t_closed)⟩
noncomputable def c5428M : Machine 4 := unpackMachine4 21253447477
noncomputable def c5428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff3c3103c73fc00c303c0ff0ffc
noncomputable def c5428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff33bc3333ffff20fcb3f23fc8cce
noncomputable def c5428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c5428tl c5428tr
noncomputable def c5428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5428t⟩
theorem c5428tl_closed : every (GhostNGram.checkLocal c5428M c5428S 1) c5428tl.values = true := by
  decide +kernel
theorem c5428tr_closed : every (GhostNGram.checkLocal c5428M c5428S 1) c5428tr.values = true := by
  decide +kernel
theorem c5428t_closed : every (GhostNGram.checkLocal c5428M c5428S 1) c5428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c5428tl c5428tr (by decide +kernel) c5428tl_closed c5428tr_closed
noncomputable def c5428 : VerifiedNonhalting4 := ⟨c5428M,
  GhostNGram.check_neverHalts c5428M c5428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5428t_closed)⟩
noncomputable def c5429M : Machine 4 := unpackMachine4 21701447477
noncomputable def c5429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32fff00f1c3c73fc00c303c0ff0ffc
noncomputable def c5429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcccecfc8ff2ffcbcce
noncomputable def c5429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5429tl c5429tr
noncomputable def c5429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5429t⟩
theorem c5429tl_closed : every (GhostNGram.checkLocal c5429M c5429S 1) c5429tl.values = true := by
  decide +kernel
theorem c5429tr_closed : every (GhostNGram.checkLocal c5429M c5429S 1) c5429tr.values = true := by
  decide +kernel
theorem c5429t_closed : every (GhostNGram.checkLocal c5429M c5429S 1) c5429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5429tl c5429tr (by decide +kernel) c5429tl_closed c5429tr_closed
noncomputable def c5429 : VerifiedNonhalting4 := ⟨c5429M,
  GhostNGram.check_neverHalts c5429M c5429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5429t_closed)⟩
noncomputable def c5430M : Machine 4 := unpackMachine4 20488655477
noncomputable def c5430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffcce33ffff2cfc8ff2333b00d03c70f13ff00300ff33fcfff03f2
noncomputable def c5430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5430t⟩
theorem c5430t_closed : every (GhostNGram.checkLocal c5430M c5430S 1) c5430t.values = true := by
  decide +kernel
noncomputable def c5430 : VerifiedNonhalting4 := ⟨c5430M,
  GhostNGram.check_neverHalts c5430M c5430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5430t_closed)⟩
noncomputable def c5431M : Machine 4 := unpackMachine4 20488695477
noncomputable def c5431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce33ff30d03343f20ff00f100c0c300cc300d
noncomputable def c5431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5431t⟩
theorem c5431t_closed : every (GhostNGram.checkLocal c5431M c5431S 1) c5431t.values = true := by
  decide +kernel
noncomputable def c5431 : VerifiedNonhalting4 := ⟨c5431M,
  GhostNGram.check_neverHalts c5431M c5431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5431t_closed)⟩
noncomputable def c5432M : Machine 4 := unpackMachine4 20619847477
noncomputable def c5432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303233cb0f1c0c40f100cb3fc3ff3cfc00c0cfc0ff3ffc
noncomputable def c5432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff338c03f0ff00ef038ff20fcb3f2ffc8cce
noncomputable def c5432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c5432tl c5432tr
noncomputable def c5432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5432t⟩
theorem c5432tl_closed : every (GhostNGram.checkLocal c5432M c5432S 1) c5432tl.values = true := by
  decide +kernel
theorem c5432tr_closed : every (GhostNGram.checkLocal c5432M c5432S 1) c5432tr.values = true := by
  decide +kernel
theorem c5432t_closed : every (GhostNGram.checkLocal c5432M c5432S 1) c5432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c5432tl c5432tr (by decide +kernel) c5432tl_closed c5432tr_closed
noncomputable def c5432 : VerifiedNonhalting4 := ⟨c5432M,
  GhostNGram.check_neverHalts c5432M c5432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5432t_closed)⟩
noncomputable def c5433M : Machine 4 := unpackMachine4 20747847477
noncomputable def c5433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb0f100c83f23ff3ffc00c03fccff00f1
noncomputable def c5433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc00cc0333ffcceffcb00e3338003
noncomputable def c5433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5433tl c5433tr
noncomputable def c5433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5433t⟩
theorem c5433tl_closed : every (GhostNGram.checkLocal c5433M c5433S 1) c5433tl.values = true := by
  decide +kernel
theorem c5433tr_closed : every (GhostNGram.checkLocal c5433M c5433S 1) c5433tr.values = true := by
  decide +kernel
theorem c5433t_closed : every (GhostNGram.checkLocal c5433M c5433S 1) c5433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5433tl c5433tr (by decide +kernel) c5433tl_closed c5433tr_closed
noncomputable def c5433 : VerifiedNonhalting4 := ⟨c5433M,
  GhostNGram.check_neverHalts c5433M c5433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5433t_closed)⟩
noncomputable def c5434M : Machine 4 := unpackMachine4 21067847477
noncomputable def c5434tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fc00ff303fc30ff0c0f0000c000f0c03c3c0f0
noncomputable def c5434tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4fffcffff03ffcc3ff0cffcf3ff33ffc
noncomputable def c5434tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c5434tlll c5434tllr
noncomputable def c5434tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32ccfc4f3f1fcfc7c3f100fc703f130fc433f1
noncomputable def c5434tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcb0ff233fcbc3f200fcb03f230fc80ff2
noncomputable def c5434tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c5434tlrl c5434tlrr
noncomputable def c5434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c5434tll c5434tlr
noncomputable def c5434trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ce3003800cec0338000ecffc8fff2fffcb000e
noncomputable def c5434trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3bc3ce0cf3b03ce0c33b30ce00f38c3ce
noncomputable def c5434trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c5434trll c5434trlr
noncomputable def c5434trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffce0ff3b3fce3ff38cfcefcf380fcec3f3bcfce
noncomputable def c5434trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfff33ff3cfff30ff000ff003f0c3fc33ff
noncomputable def c5434trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c5434trrl c5434trrr
noncomputable def c5434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c5434trl c5434trr
noncomputable def c5434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c5434tl c5434tr
noncomputable def c5434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c5434t⟩
theorem c5434tlll_closed : every (GhostNGram.checkLocal c5434M c5434S 2) c5434tlll.values = true := by
  decide +kernel
theorem c5434tllr_closed : every (GhostNGram.checkLocal c5434M c5434S 2) c5434tllr.values = true := by
  decide +kernel
theorem c5434tll_closed : every (GhostNGram.checkLocal c5434M c5434S 2) c5434tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c5434tlll c5434tllr (by decide +kernel) c5434tlll_closed c5434tllr_closed
theorem c5434tlrl_closed : every (GhostNGram.checkLocal c5434M c5434S 2) c5434tlrl.values = true := by
  decide +kernel
theorem c5434tlrr_closed : every (GhostNGram.checkLocal c5434M c5434S 2) c5434tlrr.values = true := by
  decide +kernel
theorem c5434tlr_closed : every (GhostNGram.checkLocal c5434M c5434S 2) c5434tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c5434tlrl c5434tlrr (by decide +kernel) c5434tlrl_closed c5434tlrr_closed
theorem c5434tl_closed : every (GhostNGram.checkLocal c5434M c5434S 2) c5434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c5434tll c5434tlr (by decide +kernel) c5434tll_closed c5434tlr_closed
theorem c5434trll_closed : every (GhostNGram.checkLocal c5434M c5434S 2) c5434trll.values = true := by
  decide +kernel
theorem c5434trlr_closed : every (GhostNGram.checkLocal c5434M c5434S 2) c5434trlr.values = true := by
  decide +kernel
theorem c5434trl_closed : every (GhostNGram.checkLocal c5434M c5434S 2) c5434trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c5434trll c5434trlr (by decide +kernel) c5434trll_closed c5434trlr_closed
theorem c5434trrl_closed : every (GhostNGram.checkLocal c5434M c5434S 2) c5434trrl.values = true := by
  decide +kernel
theorem c5434trrr_closed : every (GhostNGram.checkLocal c5434M c5434S 2) c5434trrr.values = true := by
  decide +kernel
theorem c5434trr_closed : every (GhostNGram.checkLocal c5434M c5434S 2) c5434trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c5434trrl c5434trrr (by decide +kernel) c5434trrl_closed c5434trrr_closed
theorem c5434tr_closed : every (GhostNGram.checkLocal c5434M c5434S 2) c5434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c5434trl c5434trr (by decide +kernel) c5434trl_closed c5434trr_closed
theorem c5434t_closed : every (GhostNGram.checkLocal c5434M c5434S 2) c5434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c5434tl c5434tr (by decide +kernel) c5434tl_closed c5434tr_closed
noncomputable def c5434 : VerifiedNonhalting4 := ⟨c5434M,
  GhostNGram.check_neverHalts c5434M c5434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5434t_closed)⟩
noncomputable def c5435M : Machine 4 := unpackMachine4 21259847477
noncomputable def c5435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f0c40f1c3c4ffc00c03fccff3ffc
noncomputable def c5435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff338c3333ff00ecfc8ff2ffc8cce
noncomputable def c5435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5435tl c5435tr
noncomputable def c5435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5435t⟩
theorem c5435tl_closed : every (GhostNGram.checkLocal c5435M c5435S 1) c5435tl.values = true := by
  decide +kernel
theorem c5435tr_closed : every (GhostNGram.checkLocal c5435M c5435S 1) c5435tr.values = true := by
  decide +kernel
theorem c5435t_closed : every (GhostNGram.checkLocal c5435M c5435S 1) c5435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5435tl c5435tr (by decide +kernel) c5435tl_closed c5435tr_closed
noncomputable def c5435 : VerifiedNonhalting4 := ⟨c5435M,
  GhostNGram.check_neverHalts c5435M c5435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5435t_closed)⟩
noncomputable def c5436M : Machine 4 := unpackMachine4 21707847477
noncomputable def c5436tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fc00ff303fc30ff0c3f0000c003f0c0fc3c3f0
noncomputable def c5436tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f13fff3fffc003c43ffcc3ff0cffcf3ff33ffc
noncomputable def c5436tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c5436tlll c5436tllr
noncomputable def c5436tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300323ffc7fff1000c83ff1c3fc4cff1f3fc73ff1
noncomputable def c5436tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff233fcbcff20ffc80ff2c0fc8c3f2f0fcb0ff2
noncomputable def c5436tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c5436tlrl c5436tlrr
noncomputable def c5436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c5436tll c5436tlr
noncomputable def c5436trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cec0338c0cef0338c00efffc8000ec003800ce
noncomputable def c5436trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfceccf38f3cefcf3bc3ce00f3b03ce30f3833ce
noncomputable def c5436trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c5436trll c5436trlr
noncomputable def c5436trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fffff383033003ff3fce33f3bcfce0ff38ffce
noncomputable def c5436trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff0ffff3fff3fffcf3ffcc3fc33ffccffff3ff
noncomputable def c5436trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c5436trrl c5436trrr
noncomputable def c5436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200654) c5436trl c5436trr
noncomputable def c5436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c5436tl c5436tr
noncomputable def c5436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c5436t⟩
theorem c5436tlll_closed : every (GhostNGram.checkLocal c5436M c5436S 2) c5436tlll.values = true := by
  decide +kernel
theorem c5436tllr_closed : every (GhostNGram.checkLocal c5436M c5436S 2) c5436tllr.values = true := by
  decide +kernel
theorem c5436tll_closed : every (GhostNGram.checkLocal c5436M c5436S 2) c5436tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c5436tlll c5436tllr (by decide +kernel) c5436tlll_closed c5436tllr_closed
theorem c5436tlrl_closed : every (GhostNGram.checkLocal c5436M c5436S 2) c5436tlrl.values = true := by
  decide +kernel
theorem c5436tlrr_closed : every (GhostNGram.checkLocal c5436M c5436S 2) c5436tlrr.values = true := by
  decide +kernel
theorem c5436tlr_closed : every (GhostNGram.checkLocal c5436M c5436S 2) c5436tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c5436tlrl c5436tlrr (by decide +kernel) c5436tlrl_closed c5436tlrr_closed
theorem c5436tl_closed : every (GhostNGram.checkLocal c5436M c5436S 2) c5436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c5436tll c5436tlr (by decide +kernel) c5436tll_closed c5436tlr_closed
theorem c5436trll_closed : every (GhostNGram.checkLocal c5436M c5436S 2) c5436trll.values = true := by
  decide +kernel
theorem c5436trlr_closed : every (GhostNGram.checkLocal c5436M c5436S 2) c5436trlr.values = true := by
  decide +kernel
theorem c5436trl_closed : every (GhostNGram.checkLocal c5436M c5436S 2) c5436trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c5436trll c5436trlr (by decide +kernel) c5436trll_closed c5436trlr_closed
theorem c5436trrl_closed : every (GhostNGram.checkLocal c5436M c5436S 2) c5436trrl.values = true := by
  decide +kernel
theorem c5436trrr_closed : every (GhostNGram.checkLocal c5436M c5436S 2) c5436trrr.values = true := by
  decide +kernel
theorem c5436trr_closed : every (GhostNGram.checkLocal c5436M c5436S 2) c5436trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c5436trrl c5436trrr (by decide +kernel) c5436trrl_closed c5436trrr_closed
theorem c5436tr_closed : every (GhostNGram.checkLocal c5436M c5436S 2) c5436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200654) c5436trl c5436trr (by decide +kernel) c5436trl_closed c5436trr_closed
theorem c5436t_closed : every (GhostNGram.checkLocal c5436M c5436S 2) c5436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c5436tl c5436tr (by decide +kernel) c5436tl_closed c5436tr_closed
noncomputable def c5436 : VerifiedNonhalting4 := ⟨c5436M,
  GhostNGram.check_neverHalts c5436M c5436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5436t_closed)⟩
noncomputable def c5437M : Machine 4 := unpackMachine4 20495071477
noncomputable def c5437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f203380f10fc43cd0fc0ff000c00f033c03fc
noncomputable def c5437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccff0fff3ffc0fc0ff0f38fce00ff0ff
noncomputable def c5437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c5437tl c5437tr
noncomputable def c5437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5437t⟩
theorem c5437tl_closed : every (GhostNGram.checkLocal c5437M c5437S 1) c5437tl.values = true := by
  decide +kernel
theorem c5437tr_closed : every (GhostNGram.checkLocal c5437M c5437S 1) c5437tr.values = true := by
  decide +kernel
theorem c5437t_closed : every (GhostNGram.checkLocal c5437M c5437S 1) c5437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c5437tl c5437tr (by decide +kernel) c5437tl_closed c5437tr_closed
noncomputable def c5437 : VerifiedNonhalting4 := ⟨c5437M,
  GhostNGram.check_neverHalts c5437M c5437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5437t_closed)⟩
noncomputable def c5438M : Machine 4 := unpackMachine4 20495079477
noncomputable def c5438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f10f34ff000c0cf00fc03fc
noncomputable def c5438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3ffcfff0ff3f3b03f03fccff
noncomputable def c5438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c5438tl c5438tr
noncomputable def c5438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5438t⟩
theorem c5438tl_closed : every (GhostNGram.checkLocal c5438M c5438S 1) c5438tl.values = true := by
  decide +kernel
theorem c5438tr_closed : every (GhostNGram.checkLocal c5438M c5438S 1) c5438tr.values = true := by
  decide +kernel
theorem c5438t_closed : every (GhostNGram.checkLocal c5438M c5438S 1) c5438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c5438tl c5438tr (by decide +kernel) c5438tl_closed c5438tr_closed
noncomputable def c5438 : VerifiedNonhalting4 := ⟨c5438M,
  GhostNGram.check_neverHalts c5438M c5438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5438t_closed)⟩
noncomputable def c5439M : Machine 4 := unpackMachine4 20495095477
noncomputable def c5439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccffcfff33f3f3b03fc3fc3f203c43cd3fc00300cc0cf00ff0cce
noncomputable def c5439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5439t⟩
theorem c5439t_closed : every (GhostNGram.checkLocal c5439M c5439S 1) c5439t.values = true := by
  decide +kernel
noncomputable def c5439 : VerifiedNonhalting4 := ⟨c5439M,
  GhostNGram.check_neverHalts c5439M c5439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5439t_closed)⟩
noncomputable def c5440M : Machine 4 := unpackMachine4 20495143477
noncomputable def c5440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1f0f43fc00c0cf0f3c3c31
noncomputable def c5440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffccec0fc3f20ff4ffdfff4cce
noncomputable def c5440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5440tl c5440tr
noncomputable def c5440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5440t⟩
theorem c5440tl_closed : every (GhostNGram.checkLocal c5440M c5440S 1) c5440tl.values = true := by
  decide +kernel
theorem c5440tr_closed : every (GhostNGram.checkLocal c5440M c5440S 1) c5440tr.values = true := by
  decide +kernel
theorem c5440t_closed : every (GhostNGram.checkLocal c5440M c5440S 1) c5440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5440tl c5440tr (by decide +kernel) c5440tl_closed c5440tr_closed
noncomputable def c5440 : VerifiedNonhalting4 := ⟨c5440M,
  GhostNGram.check_neverHalts c5440M c5440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5440t_closed)⟩
noncomputable def c5441M : Machine 4 := unpackMachine4 20495151477
noncomputable def c5441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8ccec0fc0f100c0cf00ff03fd
noncomputable def c5441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5441t⟩
theorem c5441t_closed : every (GhostNGram.checkLocal c5441M c5441S 1) c5441t.values = true := by
  decide +kernel
noncomputable def c5441 : VerifiedNonhalting4 := ⟨c5441M,
  GhostNGram.check_neverHalts c5441M c5441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5441t_closed)⟩
noncomputable def c5442M : Machine 4 := unpackMachine4 20495159477
noncomputable def c5442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8ccec0fc0f100c0cf00ff03fd
noncomputable def c5442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5442t⟩
theorem c5442t_closed : every (GhostNGram.checkLocal c5442M c5442S 1) c5442t.values = true := by
  decide +kernel
noncomputable def c5442 : VerifiedNonhalting4 := ⟨c5442M,
  GhostNGram.check_neverHalts c5442M c5442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5442t_closed)⟩
noncomputable def c5443M : Machine 4 := unpackMachine4 20495175477
noncomputable def c5443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccffcfff03f3338fcec3fc3fd03c43f13fc003033c03f00ff03f2
noncomputable def c5443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5443t⟩
theorem c5443t_closed : every (GhostNGram.checkLocal c5443M c5443S 1) c5443t.values = true := by
  decide +kernel
noncomputable def c5443 : VerifiedNonhalting4 := ⟨c5443M,
  GhostNGram.check_neverHalts c5443M c5443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5443t_closed)⟩
noncomputable def c5444M : Machine 4 := unpackMachine4 20495183477
noncomputable def c5444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33ff3ffc0fccce3f3b0ff0ff40f10fc4ff000c0cf00ff03f2
noncomputable def c5444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5444t⟩
theorem c5444t_closed : every (GhostNGram.checkLocal c5444M c5444S 1) c5444t.values = true := by
  decide +kernel
noncomputable def c5444 : VerifiedNonhalting4 := ⟨c5444M,
  GhostNGram.check_neverHalts c5444M c5444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5444t_closed)⟩
noncomputable def c5445M : Machine 4 := unpackMachine4 20495191477
noncomputable def c5445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffcfffc3fcfcec0fccff0fc80f10ff4ff000c0cf00ff0cce
noncomputable def c5445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5445t⟩
theorem c5445t_closed : every (GhostNGram.checkLocal c5445M c5445S 1) c5445t.values = true := by
  decide +kernel
noncomputable def c5445 : VerifiedNonhalting4 := ⟨c5445M,
  GhostNGram.check_neverHalts c5445M c5445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5445t_closed)⟩
noncomputable def c5446M : Machine 4 := unpackMachine4 20565447477
noncomputable def c5446tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c0fcf0333c3ccf3f33c3c0f3f03c000c3c0300c0f0033c
noncomputable def c5446tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1fc3c4f3fcfcff000f1fc3f003fcffcf030fc3c3f033fc
noncomputable def c5446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c5446tll c5446tlr
noncomputable def c5446trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00e0c338f3f2fcfc8f00efc3c803f2fc0c830f23c3c833f2
noncomputable def c5446trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff03f0c3fcf0fffcf3bf003fc33833ce3cf38f03f
noncomputable def c5446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c5446trl c5446trr
noncomputable def c5446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c5446tl c5446tr
noncomputable def c5446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c5446t⟩
theorem c5446tll_closed : every (GhostNGram.checkLocal c5446M c5446S 2) c5446tll.values = true := by
  decide +kernel
theorem c5446tlr_closed : every (GhostNGram.checkLocal c5446M c5446S 2) c5446tlr.values = true := by
  decide +kernel
theorem c5446tl_closed : every (GhostNGram.checkLocal c5446M c5446S 2) c5446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c5446tll c5446tlr (by decide +kernel) c5446tll_closed c5446tlr_closed
theorem c5446trl_closed : every (GhostNGram.checkLocal c5446M c5446S 2) c5446trl.values = true := by
  decide +kernel
theorem c5446trr_closed : every (GhostNGram.checkLocal c5446M c5446S 2) c5446trr.values = true := by
  decide +kernel
theorem c5446tr_closed : every (GhostNGram.checkLocal c5446M c5446S 2) c5446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c5446trl c5446trr (by decide +kernel) c5446trl_closed c5446trr_closed
theorem c5446t_closed : every (GhostNGram.checkLocal c5446M c5446S 2) c5446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c5446tl c5446tr (by decide +kernel) c5446tl_closed c5446tr_closed
noncomputable def c5446 : VerifiedNonhalting4 := ⟨c5446M,
  GhostNGram.check_neverHalts c5446M c5446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5446t_closed)⟩
noncomputable def c5447M : Machine 4 := unpackMachine4 20629447477
noncomputable def c5447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f03fcc0c433c00c0c3cf0f0cfc
noncomputable def c5447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc03f0ffc0e33cbcf20fc8cce
noncomputable def c5447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5447tl c5447tr
noncomputable def c5447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5447t⟩
theorem c5447tl_closed : every (GhostNGram.checkLocal c5447M c5447S 1) c5447tl.values = true := by
  decide +kernel
theorem c5447tr_closed : every (GhostNGram.checkLocal c5447M c5447S 1) c5447tr.values = true := by
  decide +kernel
theorem c5447t_closed : every (GhostNGram.checkLocal c5447M c5447S 1) c5447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5447tl c5447tr (by decide +kernel) c5447tl_closed c5447tr_closed
noncomputable def c5447 : VerifiedNonhalting4 := ⟨c5447M,
  GhostNGram.check_neverHalts c5447M c5447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5447t_closed)⟩
noncomputable def c5448M : Machine 4 := unpackMachine4 20693447477
noncomputable def c5448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1fff00f1cff3cfc0ff0ffcfcf333c3cf3c3c00c0c3c0cf0cfc
noncomputable def c5448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff300cccef33bc03ffcb3f23fcbcf2f0c8cf20fcbc0e
noncomputable def c5448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5448tl c5448tr
noncomputable def c5448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5448t⟩
theorem c5448tl_closed : every (GhostNGram.checkLocal c5448M c5448S 1) c5448tl.values = true := by
  decide +kernel
theorem c5448tr_closed : every (GhostNGram.checkLocal c5448M c5448S 1) c5448tr.values = true := by
  decide +kernel
theorem c5448t_closed : every (GhostNGram.checkLocal c5448M c5448S 1) c5448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5448tl c5448tr (by decide +kernel) c5448tl_closed c5448tr_closed
noncomputable def c5448 : VerifiedNonhalting4 := ⟨c5448M,
  GhostNGram.check_neverHalts c5448M c5448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5448t_closed)⟩
noncomputable def c5449M : Machine 4 := unpackMachine4 20757447477
noncomputable def c5449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1fff00f1cff3cfc0ff0ffcfcf333c3cf3c3c00c0c3c0cf0cfc
noncomputable def c5449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccffc00fcce000fc03f038ff2ffc83f233cbcf2cfc8cce
noncomputable def c5449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5449tl c5449tr
noncomputable def c5449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5449t⟩
theorem c5449tl_closed : every (GhostNGram.checkLocal c5449M c5449S 1) c5449tl.values = true := by
  decide +kernel
theorem c5449tr_closed : every (GhostNGram.checkLocal c5449M c5449S 1) c5449tr.values = true := by
  decide +kernel
theorem c5449t_closed : every (GhostNGram.checkLocal c5449M c5449S 1) c5449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5449tl c5449tr (by decide +kernel) c5449tl_closed c5449tr_closed
noncomputable def c5449 : VerifiedNonhalting4 := ⟨c5449M,
  GhostNGram.check_neverHalts c5449M c5449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5449t_closed)⟩
noncomputable def c5450M : Machine 4 := unpackMachine4 21013447477
noncomputable def c5450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfc0ff3c3c00c003c30f033c
noncomputable def c5450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff333bc03f0fcc0ef0c8cf20fcbc0e
noncomputable def c5450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c5450tl c5450tr
noncomputable def c5450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5450t⟩
theorem c5450tl_closed : every (GhostNGram.checkLocal c5450M c5450S 1) c5450tl.values = true := by
  decide +kernel
theorem c5450tr_closed : every (GhostNGram.checkLocal c5450M c5450S 1) c5450tr.values = true := by
  decide +kernel
theorem c5450t_closed : every (GhostNGram.checkLocal c5450M c5450S 1) c5450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c5450tl c5450tr (by decide +kernel) c5450tl_closed c5450tr_closed
noncomputable def c5450 : VerifiedNonhalting4 := ⟨c5450M,
  GhostNGram.check_neverHalts c5450M c5450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5450t_closed)⟩
noncomputable def c5451M : Machine 4 := unpackMachine4 21077447477
noncomputable def c5451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4cfcf3f03fcf0f033c00c003c30f00fc
noncomputable def c5451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc0330ffc3f303bc0ef0c8cf20fc8cce
noncomputable def c5451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c5451tl c5451tr
noncomputable def c5451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5451t⟩
theorem c5451tl_closed : every (GhostNGram.checkLocal c5451M c5451S 1) c5451tl.values = true := by
  decide +kernel
theorem c5451tr_closed : every (GhostNGram.checkLocal c5451M c5451S 1) c5451tr.values = true := by
  decide +kernel
theorem c5451t_closed : every (GhostNGram.checkLocal c5451M c5451S 1) c5451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c5451tl c5451tr (by decide +kernel) c5451tl_closed c5451tr_closed
noncomputable def c5451 : VerifiedNonhalting4 := ⟨c5451M,
  GhostNGram.check_neverHalts c5451M c5451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5451t_closed)⟩
noncomputable def c5452M : Machine 4 := unpackMachine4 21269447477
noncomputable def c5452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4cfcf3f03fc0cf0f3c00c0c3cf0f3f3c
noncomputable def c5452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffccef0cfc3f0fcbc0ef0c8cf2f3c8cce
noncomputable def c5452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5452tl c5452tr
noncomputable def c5452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5452t⟩
theorem c5452tl_closed : every (GhostNGram.checkLocal c5452M c5452S 1) c5452tl.values = true := by
  decide +kernel
theorem c5452tr_closed : every (GhostNGram.checkLocal c5452M c5452S 1) c5452tr.values = true := by
  decide +kernel
theorem c5452t_closed : every (GhostNGram.checkLocal c5452M c5452S 1) c5452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5452tl c5452tr (by decide +kernel) c5452tl_closed c5452tr_closed
noncomputable def c5452 : VerifiedNonhalting4 := ⟨c5452M,
  GhostNGram.check_neverHalts c5452M c5452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5452t_closed)⟩
noncomputable def c5453M : Machine 4 := unpackMachine4 21653447477
noncomputable def c5453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4cfcf3f03fc0cf0f3c00c0c3cf0f3f3c
noncomputable def c5453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff33bc33f0ffc0e33cbcf20fc8cce
noncomputable def c5453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5453tl c5453tr
noncomputable def c5453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5453t⟩
theorem c5453tl_closed : every (GhostNGram.checkLocal c5453M c5453S 1) c5453tl.values = true := by
  decide +kernel
theorem c5453tr_closed : every (GhostNGram.checkLocal c5453M c5453S 1) c5453tr.values = true := by
  decide +kernel
theorem c5453t_closed : every (GhostNGram.checkLocal c5453M c5453S 1) c5453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5453tl c5453tr (by decide +kernel) c5453tl_closed c5453tr_closed
noncomputable def c5453 : VerifiedNonhalting4 := ⟨c5453M,
  GhostNGram.check_neverHalts c5453M c5453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5453t_closed)⟩
noncomputable def c5454M : Machine 4 := unpackMachine4 21717447477
noncomputable def c5454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0cf0f3c00c0c3cf0f3f3c
noncomputable def c5454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffccef0cfc3f0fcbc0ef0c8cf2f3c8cce
noncomputable def c5454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5454tl c5454tr
noncomputable def c5454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5454t⟩
theorem c5454tl_closed : every (GhostNGram.checkLocal c5454M c5454S 1) c5454tl.values = true := by
  decide +kernel
theorem c5454tr_closed : every (GhostNGram.checkLocal c5454M c5454S 1) c5454tr.values = true := by
  decide +kernel
theorem c5454t_closed : every (GhostNGram.checkLocal c5454M c5454S 1) c5454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5454tl c5454tr (by decide +kernel) c5454tl_closed c5454tr_closed
noncomputable def c5454 : VerifiedNonhalting4 := ⟨c5454M,
  GhostNGram.check_neverHalts c5454M c5454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5454t_closed)⟩
noncomputable def c5455M : Machine 4 := unpackMachine4 20635847477
noncomputable def c5455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff20038cf2c3c40320fcb031ccc43fc00c0cfc3ff00f1
noncomputable def c5455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3c0fc3ffcfcccef338f0ef03830efc38c03
noncomputable def c5455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c5455tl c5455tr
noncomputable def c5455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5455t⟩
theorem c5455tl_closed : every (GhostNGram.checkLocal c5455M c5455S 1) c5455tl.values = true := by
  decide +kernel
theorem c5455tr_closed : every (GhostNGram.checkLocal c5455M c5455S 1) c5455tr.values = true := by
  decide +kernel
theorem c5455t_closed : every (GhostNGram.checkLocal c5455M c5455S 1) c5455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c5455tl c5455tr (by decide +kernel) c5455tl_closed c5455tr_closed
noncomputable def c5455 : VerifiedNonhalting4 := ⟨c5455M,
  GhostNGram.check_neverHalts c5455M c5455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5455t_closed)⟩
noncomputable def c5456M : Machine 4 := unpackMachine4 21275847477
noncomputable def c5456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3333fcfce0c38cce30cc032f3c7ff1fcc40300ff3c3103c43f2
noncomputable def c5456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5456t⟩
theorem c5456t_closed : every (GhostNGram.checkLocal c5456M c5456S 1) c5456t.values = true := by
  decide +kernel
noncomputable def c5456 : VerifiedNonhalting4 := ⟨c5456M,
  GhostNGram.check_neverHalts c5456M c5456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5456t_closed)⟩
noncomputable def c5457M : Machine 4 := unpackMachine4 20709447477
noncomputable def c5457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f1c3c7032cff0ffc00c3c3c0ff3ffc
noncomputable def c5457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff300fc0333fccfecfc8ff2ffcbcfe
noncomputable def c5457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5457tl c5457tr
noncomputable def c5457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5457t⟩
theorem c5457tl_closed : every (GhostNGram.checkLocal c5457M c5457S 1) c5457tl.values = true := by
  decide +kernel
theorem c5457tr_closed : every (GhostNGram.checkLocal c5457M c5457S 1) c5457tr.values = true := by
  decide +kernel
theorem c5457t_closed : every (GhostNGram.checkLocal c5457M c5457S 1) c5457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5457tl c5457tr (by decide +kernel) c5457tl_closed c5457tr_closed
noncomputable def c5457 : VerifiedNonhalting4 := ⟨c5457M,
  GhostNGram.check_neverHalts c5457M c5457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5457t_closed)⟩
noncomputable def c5458M : Machine 4 := unpackMachine4 20773447477
noncomputable def c5458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f1c3c7c32cff0ffc00c3c3c0ff3ffc
noncomputable def c5458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc00fc0333ffcfe3fcbff233f8003
noncomputable def c5458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5458tl c5458tr
noncomputable def c5458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5458t⟩
theorem c5458tl_closed : every (GhostNGram.checkLocal c5458M c5458S 1) c5458tl.values = true := by
  decide +kernel
theorem c5458tr_closed : every (GhostNGram.checkLocal c5458M c5458S 1) c5458tr.values = true := by
  decide +kernel
theorem c5458t_closed : every (GhostNGram.checkLocal c5458M c5458S 1) c5458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5458tl c5458tr (by decide +kernel) c5458tl_closed c5458tr_closed
noncomputable def c5458 : VerifiedNonhalting4 := ⟨c5458M,
  GhostNGram.check_neverHalts c5458M c5458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5458t_closed)⟩
noncomputable def c5459M : Machine 4 := unpackMachine4 20901447477
noncomputable def c5459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f233fbc030ff00f100c0c3cf0f3c32
noncomputable def c5459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5459t⟩
theorem c5459t_closed : every (GhostNGram.checkLocal c5459M c5459S 1) c5459t.values = true := by
  decide +kernel
noncomputable def c5459 : VerifiedNonhalting4 := ⟨c5459M,
  GhostNGram.check_neverHalts c5459M c5459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5459t_closed)⟩
noncomputable def c5460M : Machine 4 := unpackMachine4 21285447477
noncomputable def c5460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333fc3f233fbcfef0c40f100c3c3c0ff3c32
noncomputable def c5460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5460t⟩
theorem c5460t_closed : every (GhostNGram.checkLocal c5460M c5460S 1) c5460t.values = true := by
  decide +kernel
noncomputable def c5460 : VerifiedNonhalting4 := ⟨c5460M,
  GhostNGram.check_neverHalts c5460M c5460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5460t_closed)⟩
noncomputable def c5461M : Machine 4 := unpackMachine4 21349447477
noncomputable def c5461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8cfef0cc0f100c3c3c0ff3c32
noncomputable def c5461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5461t⟩
theorem c5461t_closed : every (GhostNGram.checkLocal c5461M c5461S 1) c5461t.values = true := by
  decide +kernel
noncomputable def c5461 : VerifiedNonhalting4 := ⟨c5461M,
  GhostNGram.check_neverHalts c5461M c5461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5461t_closed)⟩
noncomputable def c5462M : Machine 4 := unpackMachine4 21413447477
noncomputable def c5462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8cfef0cc0f100c3c3c0ff3c32
noncomputable def c5462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5462t⟩
theorem c5462t_closed : every (GhostNGram.checkLocal c5462M c5462S 1) c5462t.values = true := by
  decide +kernel
noncomputable def c5462 : VerifiedNonhalting4 := ⟨c5462M,
  GhostNGram.check_neverHalts c5462M c5462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5462t_closed)⟩
noncomputable def c5463M : Machine 4 := unpackMachine4 21669447477
noncomputable def c5463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fccfef3fbc3303c7c3200c3c3c0ff03f2
noncomputable def c5463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5463t⟩
theorem c5463t_closed : every (GhostNGram.checkLocal c5463M c5463S 1) c5463t.values = true := by
  decide +kernel
noncomputable def c5463 : VerifiedNonhalting4 := ⟨c5463M,
  GhostNGram.check_neverHalts c5463M c5463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5463t_closed)⟩
noncomputable def c5464M : Machine 4 := unpackMachine4 21733447477
noncomputable def c5464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfe0fc8cfef0cfffc03c43fc00c3c3c3ff3c32
noncomputable def c5464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5464t⟩
theorem c5464t_closed : every (GhostNGram.checkLocal c5464M c5464S 1) c5464t.values = true := by
  decide +kernel
noncomputable def c5464 : VerifiedNonhalting4 := ⟨c5464M,
  GhostNGram.check_neverHalts c5464M c5464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5464t_closed)⟩
noncomputable def c5465M : Machine 4 := unpackMachine4 20520719477
noncomputable def c5465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fc3f230f8cfef0c40f100c00fc0ff3c0d
noncomputable def c5465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5465t⟩
theorem c5465t_closed : every (GhostNGram.checkLocal c5465M c5465S 1) c5465t.values = true := by
  decide +kernel
noncomputable def c5465 : VerifiedNonhalting4 := ⟨c5465M,
  GhostNGram.check_neverHalts c5465M c5465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5465t_closed)⟩
noncomputable def c5466M : Machine 4 := unpackMachine4 20520799477
noncomputable def c5466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc8cfe03c40300ff3c3d
noncomputable def c5466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5466t⟩
theorem c5466t_closed : every (GhostNGram.checkLocal c5466M c5466S 1) c5466t.values = true := by
  decide +kernel
noncomputable def c5466 : VerifiedNonhalting4 := ⟨c5466M,
  GhostNGram.check_neverHalts c5466M c5466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5466t_closed)⟩
noncomputable def c5467M : Machine 4 := unpackMachine4 20651847477
noncomputable def c5467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff00fc3ff0fbcf20fc8cfef0cb03103c7cfc00c0cfc0ff0cf2
noncomputable def c5467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5467t⟩
theorem c5467t_closed : every (GhostNGram.checkLocal c5467M c5467S 1) c5467t.values = true := by
  decide +kernel
noncomputable def c5467 : VerifiedNonhalting4 := ⟨c5467M,
  GhostNGram.check_neverHalts c5467M c5467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5467t_closed)⟩
noncomputable def c5468M : Machine 4 := unpackMachine4 20779847477
noncomputable def c5468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb0f1f0c83f23ff3ffc00c03fccff00f1
noncomputable def c5468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc00fc0333ffcfeffcbc3e33f8003
noncomputable def c5468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5468tl c5468tr
noncomputable def c5468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5468t⟩
theorem c5468tl_closed : every (GhostNGram.checkLocal c5468M c5468S 1) c5468tl.values = true := by
  decide +kernel
theorem c5468tr_closed : every (GhostNGram.checkLocal c5468M c5468S 1) c5468tr.values = true := by
  decide +kernel
theorem c5468t_closed : every (GhostNGram.checkLocal c5468M c5468S 1) c5468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5468tl c5468tr (by decide +kernel) c5468tl_closed c5468tr_closed
noncomputable def c5468 : VerifiedNonhalting4 := ⟨c5468M,
  GhostNGram.check_neverHalts c5468M c5468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5468t_closed)⟩
noncomputable def c5469M : Machine 4 := unpackMachine4 21099847477
noncomputable def c5469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30ffc3f33f8c3ef0fbc03f0c83fc03c4cfc00c00fcf3f03f2
noncomputable def c5469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5469t⟩
theorem c5469t_closed : every (GhostNGram.checkLocal c5469M c5469S 1) c5469t.values = true := by
  decide +kernel
noncomputable def c5469 : VerifiedNonhalting4 := ⟨c5469M,
  GhostNGram.check_neverHalts c5469M c5469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5469t_closed)⟩
noncomputable def c5470M : Machine 4 := unpackMachine4 21291847477
noncomputable def c5470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffc3e33fbcfe03c7c3200c03fcf0c43f2
noncomputable def c5470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5470t⟩
theorem c5470t_closed : every (GhostNGram.checkLocal c5470M c5470S 1) c5470t.values = true := by
  decide +kernel
noncomputable def c5470 : VerifiedNonhalting4 := ⟨c5470M,
  GhostNGram.check_neverHalts c5470M c5470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5470t_closed)⟩
noncomputable def c5471M : Machine 4 := unpackMachine4 21739847477
noncomputable def c5471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfef0f8cfef0cc0f1f0c8ffc00c03fcfff03f2
noncomputable def c5471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5471t⟩
theorem c5471t_closed : every (GhostNGram.checkLocal c5471M c5471S 1) c5471t.values = true := by
  decide +kernel
noncomputable def c5471 : VerifiedNonhalting4 := ⟨c5471M,
  GhostNGram.check_neverHalts c5471M c5471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5471t_closed)⟩
noncomputable def c5472M : Machine 4 := unpackMachine4 20655047477
noncomputable def c5472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff33f83f2f0fbc0333cb03103c7cfc00c0cfc0ff3cf2
noncomputable def c5472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5472t⟩
theorem c5472t_closed : every (GhostNGram.checkLocal c5472M c5472S 1) c5472t.values = true := by
  decide +kernel
noncomputable def c5472 : VerifiedNonhalting4 := ⟨c5472M,
  GhostNGram.check_neverHalts c5472M c5472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5472t_closed)⟩
noncomputable def c5473M : Machine 4 := unpackMachine4 20783047477
noncomputable def c5473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcbffc03c70f10ff33fc00c0cfcf3f0ffc
noncomputable def c5473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccfff3f8003ffcbc3e33fb003
noncomputable def c5473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5473tl c5473tr
noncomputable def c5473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5473t⟩
theorem c5473tl_closed : every (GhostNGram.checkLocal c5473M c5473S 1) c5473tl.values = true := by
  decide +kernel
theorem c5473tr_closed : every (GhostNGram.checkLocal c5473M c5473S 1) c5473tr.values = true := by
  decide +kernel
theorem c5473t_closed : every (GhostNGram.checkLocal c5473M c5473S 1) c5473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5473tl c5473tr (by decide +kernel) c5473tl_closed c5473tr_closed
noncomputable def c5473 : VerifiedNonhalting4 := ⟨c5473M,
  GhostNGram.check_neverHalts c5473M c5473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5473t_closed)⟩
noncomputable def c5474M : Machine 4 := unpackMachine4 21103047477
noncomputable def c5474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff00fc3e33f8c3f0fc83fc03c4cfc00c00fcf3f0c3e
noncomputable def c5474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5474t⟩
theorem c5474t_closed : every (GhostNGram.checkLocal c5474M c5474S 1) c5474t.values = true := by
  decide +kernel
noncomputable def c5474 : VerifiedNonhalting4 := ⟨c5474M,
  GhostNGram.check_neverHalts c5474M c5474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5474t_closed)⟩
noncomputable def c5475M : Machine 4 := unpackMachine4 21295047477
noncomputable def c5475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffcfef0f8cfef0cfc3103c7cfc00c0cfc0ff03f2
noncomputable def c5475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5475t⟩
theorem c5475t_closed : every (GhostNGram.checkLocal c5475M c5475S 1) c5475t.values = true := by
  decide +kernel
noncomputable def c5475 : VerifiedNonhalting4 := ⟨c5475M,
  GhostNGram.check_neverHalts c5475M c5475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5475t_closed)⟩
noncomputable def c5476M : Machine 4 := unpackMachine4 21743047477
noncomputable def c5476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff3fbc3e33fbc3303c4ffcfff3cfc00c0cfc0ff03f2
noncomputable def c5476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5476t⟩
theorem c5476t_closed : every (GhostNGram.checkLocal c5476M c5476S 1) c5476t.values = true := by
  decide +kernel
noncomputable def c5476 : VerifiedNonhalting4 := ⟨c5476M,
  GhostNGram.check_neverHalts c5476M c5476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5476t_closed)⟩
noncomputable def c5477M : Machine 4 := unpackMachine4 20610311597
noncomputable def c5477tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c4ffcfff3cfc00c03f033f03fc
noncomputable def c5477tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb3cd30cb0cd0fc700d03343cd
noncomputable def c5477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5477tll c5477tlr
noncomputable def c5477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffc3f3f0ffc333ffcc3f00ccc3f3c8f32fcc8cf20fc83c3
noncomputable def c5477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5477tl c5477tr
noncomputable def c5477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5477t⟩
theorem c5477tll_closed : every (GhostNGram.checkLocal c5477M c5477S 1) c5477tll.values = true := by
  decide +kernel
theorem c5477tlr_closed : every (GhostNGram.checkLocal c5477M c5477S 1) c5477tlr.values = true := by
  decide +kernel
theorem c5477tl_closed : every (GhostNGram.checkLocal c5477M c5477S 1) c5477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5477tll c5477tlr (by decide +kernel) c5477tll_closed c5477tlr_closed
theorem c5477tr_closed : every (GhostNGram.checkLocal c5477M c5477S 1) c5477tr.values = true := by
  decide +kernel
theorem c5477t_closed : every (GhostNGram.checkLocal c5477M c5477S 1) c5477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5477tl c5477tr (by decide +kernel) c5477tl_closed c5477tr_closed
noncomputable def c5477 : VerifiedNonhalting4 := ⟨c5477M,
  GhostNGram.check_neverHalts c5477M c5477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5477t_closed)⟩
noncomputable def c5478M : Machine 4 := unpackMachine4 20610359597
noncomputable def c5478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f20f0cc3f03c40fd00c00fc0ff03fd
noncomputable def c5478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5478t⟩
theorem c5478t_closed : every (GhostNGram.checkLocal c5478M c5478S 1) c5478t.values = true := by
  decide +kernel
noncomputable def c5478 : VerifiedNonhalting4 := ⟨c5478M,
  GhostNGram.check_neverHalts c5478M c5478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5478t_closed)⟩
noncomputable def c5479M : Machine 4 := unpackMachine4 20683847597
noncomputable def c5479t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc30c3fc30030033803cecc00cc03200fc800f1000c003fc000c8000e
noncomputable def c5479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c5479t⟩
theorem c5479t_closed : every (GhostNGram.checkLocal c5479M c5479S 2) c5479t.values = true := by
  decide +kernel
noncomputable def c5479 : VerifiedNonhalting4 := ⟨c5479M,
  GhostNGram.check_neverHalts c5479M c5479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5479t_closed)⟩
noncomputable def c5480M : Machine 4 := unpackMachine4 20687047597
noncomputable def c5480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff00fc3ce0f0c0ff0fc80f10fc43f000c00f00ff00ce
noncomputable def c5480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5480t⟩
theorem c5480t_closed : every (GhostNGram.checkLocal c5480M c5480S 1) c5480t.values = true := by
  decide +kernel
noncomputable def c5480 : VerifiedNonhalting4 := ⟨c5480M,
  GhostNGram.check_neverHalts c5480M c5480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5480t_closed)⟩
noncomputable def c5481M : Machine 4 := unpackMachine4 20699847597
noncomputable def c5481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccbf0320cccb3332300cbc032000c003fc003c4f032
noncomputable def c5481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff3c30c33c303f0f3003f0038c0ce00f3bf003
noncomputable def c5481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c5481tl c5481tr
noncomputable def c5481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c5481t⟩
theorem c5481tl_closed : every (GhostNGram.checkLocal c5481M c5481S 2) c5481tl.values = true := by
  decide +kernel
theorem c5481tr_closed : every (GhostNGram.checkLocal c5481M c5481S 2) c5481tr.values = true := by
  decide +kernel
theorem c5481t_closed : every (GhostNGram.checkLocal c5481M c5481S 2) c5481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c5481tl c5481tr (by decide +kernel) c5481tl_closed c5481tr_closed
noncomputable def c5481 : VerifiedNonhalting4 := ⟨c5481M,
  GhostNGram.check_neverHalts c5481M c5481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5481t_closed)⟩
noncomputable def c5482M : Machine 4 := unpackMachine4 20703047597
noncomputable def c5482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c30f3830330fc0f20fc83fc00c00fc03c40ce
noncomputable def c5482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5482t⟩
theorem c5482t_closed : every (GhostNGram.checkLocal c5482M c5482S 1) c5482t.values = true := by
  decide +kernel
noncomputable def c5482 : VerifiedNonhalting4 := ⟨c5482M,
  GhostNGram.check_neverHalts c5482M c5482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5482t_closed)⟩
noncomputable def c5483M : Machine 4 := unpackMachine4 20709447597
noncomputable def c5483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3c303f83fe03fc3f13ff00f133f00300fc0c3c0ff03f2
noncomputable def c5483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5483t⟩
theorem c5483t_closed : every (GhostNGram.checkLocal c5483M c5483S 1) c5483t.values = true := by
  decide +kernel
noncomputable def c5483 : VerifiedNonhalting4 := ⟨c5483M,
  GhostNGram.check_neverHalts c5483M c5483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5483t_closed)⟩
noncomputable def c5484M : Machine 4 := unpackMachine4 20715847597
noncomputable def c5484t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c30ffcc00c30fe00ffbf00300fcbc032fc0c800f1000c003fc300c8f03e
noncomputable def c5484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c5484t⟩
theorem c5484t_closed : every (GhostNGram.checkLocal c5484M c5484S 2) c5484t.values = true := by
  decide +kernel
noncomputable def c5484 : VerifiedNonhalting4 := ⟨c5484M,
  GhostNGram.check_neverHalts c5484M c5484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5484t_closed)⟩
noncomputable def c5485M : Machine 4 := unpackMachine4 20719047597
noncomputable def c5485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe0f0cc3f03c43f200c00fc0ff00fe
noncomputable def c5485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5485t⟩
theorem c5485t_closed : every (GhostNGram.checkLocal c5485M c5485S 1) c5485t.values = true := by
  decide +kernel
noncomputable def c5485 : VerifiedNonhalting4 := ⟨c5485M,
  GhostNGram.check_neverHalts c5485M c5485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5485t_closed)⟩
noncomputable def c5486M : Machine 4 := unpackMachine4 21035847597
noncomputable def c5486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83f10cc8cf20ff0ffc00c03f033f00f1
noncomputable def c5486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3f0fc3f0cf8cc30f0ccff
noncomputable def c5486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5486tl c5486tr
noncomputable def c5486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5486t⟩
theorem c5486tl_closed : every (GhostNGram.checkLocal c5486M c5486S 1) c5486tl.values = true := by
  decide +kernel
theorem c5486tr_closed : every (GhostNGram.checkLocal c5486M c5486S 1) c5486tr.values = true := by
  decide +kernel
theorem c5486t_closed : every (GhostNGram.checkLocal c5486M c5486S 1) c5486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5486tl c5486tr (by decide +kernel) c5486tl_closed c5486tr_closed
noncomputable def c5486 : VerifiedNonhalting4 := ⟨c5486M,
  GhostNGram.check_neverHalts c5486M c5486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5486t_closed)⟩
noncomputable def c5487M : Machine 4 := unpackMachine4 21250263597
noncomputable def c5487tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c4003130ff3c3fcc00c7c0fc00ff300fc000c000fc303f303fc
noncomputable def c5487tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3cd003cb33cdfc33433cd3cf3430cdcc334c0cd30037c00df0334f0cd
noncomputable def c5487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c5487tll c5487tlr
noncomputable def c5487trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f33cfcfc3f3c0fccc3f30cfccc3f2f0fc803f2303cbc0f2c0fc803f3
noncomputable def c5487trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ff30fffffcc303fcc0fc3ff3cffcccff303fcf0ff3f3fccfff3
noncomputable def c5487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c5487trl c5487trr
noncomputable def c5487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c5487tl c5487tr
noncomputable def c5487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c5487t⟩
theorem c5487tll_closed : every (GhostNGram.checkLocal c5487M c5487S 2) c5487tll.values = true := by
  decide +kernel
theorem c5487tlr_closed : every (GhostNGram.checkLocal c5487M c5487S 2) c5487tlr.values = true := by
  decide +kernel
theorem c5487tl_closed : every (GhostNGram.checkLocal c5487M c5487S 2) c5487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c5487tll c5487tlr (by decide +kernel) c5487tll_closed c5487tlr_closed
theorem c5487trl_closed : every (GhostNGram.checkLocal c5487M c5487S 2) c5487trl.values = true := by
  decide +kernel
theorem c5487trr_closed : every (GhostNGram.checkLocal c5487M c5487S 2) c5487trr.values = true := by
  decide +kernel
theorem c5487tr_closed : every (GhostNGram.checkLocal c5487M c5487S 2) c5487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c5487trl c5487trr (by decide +kernel) c5487trl_closed c5487trr_closed
theorem c5487t_closed : every (GhostNGram.checkLocal c5487M c5487S 2) c5487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c5487tl c5487tr (by decide +kernel) c5487tl_closed c5487tr_closed
noncomputable def c5487 : VerifiedNonhalting4 := ⟨c5487M,
  GhostNGram.check_neverHalts c5487M c5487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5487t_closed)⟩
noncomputable def c5488M : Machine 4 := unpackMachine4 21250279597
noncomputable def c5488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c43f13334ff000c0cf00fc03fc
noncomputable def c5488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcffc0ff0fc83f3c0ff0ff
noncomputable def c5488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5488tl c5488tr
noncomputable def c5488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5488t⟩
theorem c5488tl_closed : every (GhostNGram.checkLocal c5488M c5488S 1) c5488tl.values = true := by
  decide +kernel
theorem c5488tr_closed : every (GhostNGram.checkLocal c5488M c5488S 1) c5488tr.values = true := by
  decide +kernel
theorem c5488t_closed : every (GhostNGram.checkLocal c5488M c5488S 1) c5488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5488tl c5488tr (by decide +kernel) c5488tl_closed c5488tr_closed
noncomputable def c5488 : VerifiedNonhalting4 := ⟨c5488M,
  GhostNGram.check_neverHalts c5488M c5488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5488t_closed)⟩
noncomputable def c5489M : Machine 4 := unpackMachine4 21250335597
noncomputable def c5489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff3ff43f20fcfffc03c7cfc00c3c3c0ff0cfd
noncomputable def c5489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5489t⟩
theorem c5489t_closed : every (GhostNGram.checkLocal c5489M c5489S 1) c5489t.values = true := by
  decide +kernel
noncomputable def c5489 : VerifiedNonhalting4 := ⟨c5489M,
  GhostNGram.check_neverHalts c5489M c5489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5489t_closed)⟩
noncomputable def c5490M : Machine 4 := unpackMachine4 21250359597
noncomputable def c5490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc43fc00c03f033f0ffc
noncomputable def c5490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fc83f3f0ffcff
noncomputable def c5490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5490tl c5490tr
noncomputable def c5490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5490t⟩
theorem c5490tl_closed : every (GhostNGram.checkLocal c5490M c5490S 1) c5490tl.values = true := by
  decide +kernel
theorem c5490tr_closed : every (GhostNGram.checkLocal c5490M c5490S 1) c5490tr.values = true := by
  decide +kernel
theorem c5490t_closed : every (GhostNGram.checkLocal c5490M c5490S 1) c5490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5490tl c5490tr (by decide +kernel) c5490tl_closed c5490tr_closed
noncomputable def c5490 : VerifiedNonhalting4 := ⟨c5490M,
  GhostNGram.check_neverHalts c5490M c5490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5490t_closed)⟩
noncomputable def c5491M : Machine 4 := unpackMachine4 21317447597
noncomputable def c5491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcbc0e03c4cf1f3c70fc0ff303c00c303003f33fc
noncomputable def c5491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f33fcfff3ff38cf3f3383ce3f3bcf3
noncomputable def c5491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c5491tl c5491tr
noncomputable def c5491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5491t⟩
theorem c5491tl_closed : every (GhostNGram.checkLocal c5491M c5491S 1) c5491tl.values = true := by
  decide +kernel
theorem c5491tr_closed : every (GhostNGram.checkLocal c5491M c5491S 1) c5491tr.values = true := by
  decide +kernel
theorem c5491t_closed : every (GhostNGram.checkLocal c5491M c5491S 1) c5491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c5491tl c5491tr (by decide +kernel) c5491tl_closed c5491tr_closed
noncomputable def c5491 : VerifiedNonhalting4 := ⟨c5491M,
  GhostNGram.check_neverHalts c5491M c5491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5491t_closed)⟩
noncomputable def c5492M : Machine 4 := unpackMachine4 21323847597
noncomputable def c5492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3033bc3f2c003b03f2fc0c803f230fc80032003c700f130ff0003000ff303fcf0ff0f032
noncomputable def c5492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3fffff30c3ff3ff3f3fcc3ff33ffcf0ff3fc0cc0ff3fcf3833ceccf38f3ce0c0cccff3
noncomputable def c5492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c5492tl c5492tr
noncomputable def c5492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c5492t⟩
theorem c5492tl_closed : every (GhostNGram.checkLocal c5492M c5492S 2) c5492tl.values = true := by
  decide +kernel
theorem c5492tr_closed : every (GhostNGram.checkLocal c5492M c5492S 2) c5492tr.values = true := by
  decide +kernel
theorem c5492t_closed : every (GhostNGram.checkLocal c5492M c5492S 2) c5492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c5492tl c5492tr (by decide +kernel) c5492tl_closed c5492tr_closed
noncomputable def c5492 : VerifiedNonhalting4 := ⟨c5492M,
  GhostNGram.check_neverHalts c5492M c5492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5492t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
