import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c5493M : Machine 4 := unpackMachine4 21339847597
noncomputable def c5493tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfc00c03f033f03fc
noncomputable def c5493tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e0038c0ef0383f2f0cbf32f3cbff2
noncomputable def c5493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5493tll c5493tlr
noncomputable def c5493trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3330cfc333cccfcefc38ccef33bfce
noncomputable def c5493trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f0fcfff3f0fccff
noncomputable def c5493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c5493trl c5493trr
noncomputable def c5493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c5493tl c5493tr
noncomputable def c5493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5493t⟩
theorem c5493tll_closed : every (GhostNGram.checkLocal c5493M c5493S 1) c5493tll.values = true := by
  decide +kernel
theorem c5493tlr_closed : every (GhostNGram.checkLocal c5493M c5493S 1) c5493tlr.values = true := by
  decide +kernel
theorem c5493tl_closed : every (GhostNGram.checkLocal c5493M c5493S 1) c5493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5493tll c5493tlr (by decide +kernel) c5493tll_closed c5493tlr_closed
theorem c5493trl_closed : every (GhostNGram.checkLocal c5493M c5493S 1) c5493trl.values = true := by
  decide +kernel
theorem c5493trr_closed : every (GhostNGram.checkLocal c5493M c5493S 1) c5493trr.values = true := by
  decide +kernel
theorem c5493tr_closed : every (GhostNGram.checkLocal c5493M c5493S 1) c5493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c5493trl c5493trr (by decide +kernel) c5493trl_closed c5493trr_closed
theorem c5493t_closed : every (GhostNGram.checkLocal c5493M c5493S 1) c5493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c5493tl c5493tr (by decide +kernel) c5493tl_closed c5493tr_closed
noncomputable def c5493 : VerifiedNonhalting4 := ⟨c5493M,
  GhostNGram.check_neverHalts c5493M c5493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5493t_closed)⟩
noncomputable def c5494M : Machine 4 := unpackMachine4 21349447597
noncomputable def c5494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff33f8ffe0fcfffc03c7cfc00c3c3c0ff03f2
noncomputable def c5494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5494t⟩
theorem c5494t_closed : every (GhostNGram.checkLocal c5494M c5494S 1) c5494t.values = true := by
  decide +kernel
noncomputable def c5494 : VerifiedNonhalting4 := ⟨c5494M,
  GhostNGram.check_neverHalts c5494M c5494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5494t_closed)⟩
noncomputable def c5495M : Machine 4 := unpackMachine4 21355847597
noncomputable def c5495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff0ccffefff83f333f83f2f0f80f100c03fcf0cbcfe
noncomputable def c5495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5495t⟩
theorem c5495t_closed : every (GhostNGram.checkLocal c5495M c5495S 1) c5495t.values = true := by
  decide +kernel
noncomputable def c5495 : VerifiedNonhalting4 := ⟨c5495M,
  GhostNGram.check_neverHalts c5495M c5495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5495t_closed)⟩
noncomputable def c5496M : Machine 4 := unpackMachine4 21359047597
noncomputable def c5496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f10fc43fc00c03f033f0ffc
noncomputable def c5496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3ff83f3f0ffcff
noncomputable def c5496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5496tl c5496tr
noncomputable def c5496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5496t⟩
theorem c5496tl_closed : every (GhostNGram.checkLocal c5496M c5496S 1) c5496tl.values = true := by
  decide +kernel
theorem c5496tr_closed : every (GhostNGram.checkLocal c5496M c5496S 1) c5496tr.values = true := by
  decide +kernel
theorem c5496t_closed : every (GhostNGram.checkLocal c5496M c5496S 1) c5496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5496tl c5496tr (by decide +kernel) c5496tl_closed c5496tr_closed
noncomputable def c5496 : VerifiedNonhalting4 := ⟨c5496M,
  GhostNGram.check_neverHalts c5496M c5496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5496t_closed)⟩
noncomputable def c5497M : Machine 4 := unpackMachine4 21765455277
noncomputable def c5497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc800e03c403003303cd
noncomputable def c5497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5497t⟩
theorem c5497t_closed : every (GhostNGram.checkLocal c5497M c5497S 1) c5497t.values = true := by
  decide +kernel
noncomputable def c5497 : VerifiedNonhalting4 := ⟨c5497M,
  GhostNGram.check_neverHalts c5497M c5497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5497t_closed)⟩
noncomputable def c5498M : Machine 4 := unpackMachine4 21781455277
noncomputable def c5498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc800e03c403003303cd
noncomputable def c5498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5498t⟩
theorem c5498t_closed : every (GhostNGram.checkLocal c5498M c5498S 1) c5498t.values = true := by
  decide +kernel
noncomputable def c5498 : VerifiedNonhalting4 := ⟨c5498M,
  GhostNGram.check_neverHalts c5498M c5498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5498t_closed)⟩
noncomputable def c5499M : Machine 4 := unpackMachine4 21813455277
noncomputable def c5499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff03f83f200f83fe0fc43cc03c43f000c00f003303cd
noncomputable def c5499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5499t⟩
theorem c5499t_closed : every (GhostNGram.checkLocal c5499M c5499S 1) c5499t.values = true := by
  decide +kernel
noncomputable def c5499 : VerifiedNonhalting4 := ⟨c5499M,
  GhostNGram.check_neverHalts c5499M c5499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5499t_closed)⟩
noncomputable def c5500M : Machine 4 := unpackMachine4 21816655277
noncomputable def c5500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc803e03c403003303cd
noncomputable def c5500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5500t⟩
theorem c5500t_closed : every (GhostNGram.checkLocal c5500M c5500S 1) c5500t.values = true := by
  decide +kernel
noncomputable def c5500 : VerifiedNonhalting4 := ⟨c5500M,
  GhostNGram.check_neverHalts c5500M c5500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5500t_closed)⟩
noncomputable def c5501M : Machine 4 := unpackMachine4 21762255297
noncomputable def c5501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc803f03c403003303cd
noncomputable def c5501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5501t⟩
theorem c5501t_closed : every (GhostNGram.checkLocal c5501M c5501S 1) c5501t.values = true := by
  decide +kernel
noncomputable def c5501 : VerifiedNonhalting4 := ⟨c5501M,
  GhostNGram.check_neverHalts c5501M c5501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5501t_closed)⟩
noncomputable def c5502M : Machine 4 := unpackMachine4 21890255377
noncomputable def c5502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd0cc83cdcf34fcd03c70f100c00ccc33300d
noncomputable def c5502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fccc3f30ccffcfc8ff23ccbf320fcbff2
noncomputable def c5502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5502tl c5502tr
noncomputable def c5502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5502t⟩
theorem c5502tl_closed : every (GhostNGram.checkLocal c5502M c5502S 1) c5502tl.values = true := by
  decide +kernel
theorem c5502tr_closed : every (GhostNGram.checkLocal c5502M c5502S 1) c5502tr.values = true := by
  decide +kernel
theorem c5502t_closed : every (GhostNGram.checkLocal c5502M c5502S 1) c5502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5502tl c5502tr (by decide +kernel) c5502tl_closed c5502tr_closed
noncomputable def c5502 : VerifiedNonhalting4 := ⟨c5502M,
  GhostNGram.check_neverHalts c5502M c5502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5502t_closed)⟩
noncomputable def c5503M : Machine 4 := unpackMachine4 21954255397
noncomputable def c5503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0cb3cdc3343cd3f340f1c3c40cc00c000cc3300cd
noncomputable def c5503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcf030c0f30330fc003c00f3f2c3c83f23fc8c03
noncomputable def c5503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5503tl c5503tr
noncomputable def c5503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5503t⟩
theorem c5503tl_closed : every (GhostNGram.checkLocal c5503M c5503S 1) c5503tl.values = true := by
  decide +kernel
theorem c5503tr_closed : every (GhostNGram.checkLocal c5503M c5503S 1) c5503tr.values = true := by
  decide +kernel
theorem c5503t_closed : every (GhostNGram.checkLocal c5503M c5503S 1) c5503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5503tl c5503tr (by decide +kernel) c5503tl_closed c5503tr_closed
noncomputable def c5503 : VerifiedNonhalting4 := ⟨c5503M,
  GhostNGram.check_neverHalts c5503M c5503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5503t_closed)⟩
noncomputable def c5504M : Machine 4 := unpackMachine4 22594255397
noncomputable def c5504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ccfc3f30cccf20fcbc330f34ccdf3340cc00c300c03c7c32
noncomputable def c5504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5504t⟩
theorem c5504t_closed : every (GhostNGram.checkLocal c5504M c5504S 1) c5504t.values = true := by
  decide +kernel
noncomputable def c5504 : VerifiedNonhalting4 := ⟨c5504M,
  GhostNGram.check_neverHalts c5504M c5504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5504t_closed)⟩
noncomputable def c5505M : Machine 4 := unpackMachine4 21765455477
noncomputable def c5505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f230383ce03c4cf100c303003f03cd
noncomputable def c5505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5505t⟩
theorem c5505t_closed : every (GhostNGram.checkLocal c5505M c5505S 1) c5505t.values = true := by
  decide +kernel
noncomputable def c5505 : VerifiedNonhalting4 := ⟨c5505M,
  GhostNGram.check_neverHalts c5505M c5505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5505t_closed)⟩
noncomputable def c5506M : Machine 4 := unpackMachine4 21784655477
noncomputable def c5506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2303800d00c00fc03c43cd
noncomputable def c5506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5506t⟩
theorem c5506t_closed : every (GhostNGram.checkLocal c5506M c5506S 1) c5506t.values = true := by
  decide +kernel
noncomputable def c5506 : VerifiedNonhalting4 := ⟨c5506M,
  GhostNGram.check_neverHalts c5506M c5506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5506t_closed)⟩
noncomputable def c5507M : Machine 4 := unpackMachine4 21791055477
noncomputable def c5507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc0e00fc3cd00c00fc03c43f2
noncomputable def c5507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5507t⟩
theorem c5507t_closed : every (GhostNGram.checkLocal c5507M c5507S 1) c5507t.values = true := by
  decide +kernel
noncomputable def c5507 : VerifiedNonhalting4 := ⟨c5507M,
  GhostNGram.check_neverHalts c5507M c5507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5507t_closed)⟩
noncomputable def c5508M : Machine 4 := unpackMachine4 21813455477
noncomputable def c5508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc8c3e03c403003f03cd
noncomputable def c5508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5508t⟩
theorem c5508t_closed : every (GhostNGram.checkLocal c5508M c5508S 1) c5508t.values = true := by
  decide +kernel
noncomputable def c5508 : VerifiedNonhalting4 := ⟨c5508M,
  GhostNGram.check_neverHalts c5508M c5508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5508t_closed)⟩
noncomputable def c5509M : Machine 4 := unpackMachine4 21819855477
noncomputable def c5509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e03f83cd00c00fc03c43f2
noncomputable def c5509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5509t⟩
theorem c5509t_closed : every (GhostNGram.checkLocal c5509M c5509S 1) c5509t.values = true := by
  decide +kernel
noncomputable def c5509 : VerifiedNonhalting4 := ⟨c5509M,
  GhostNGram.check_neverHalts c5509M c5509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5509t_closed)⟩
noncomputable def c5510M : Machine 4 := unpackMachine4 21823055477
noncomputable def c5510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fccfe3ff8cff0fc83f10f343fc00c00fc03c4c3e
noncomputable def c5510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5510t⟩
theorem c5510t_closed : every (GhostNGram.checkLocal c5510M c5510S 1) c5510t.values = true := by
  decide +kernel
noncomputable def c5510 : VerifiedNonhalting4 := ⟨c5510M,
  GhostNGram.check_neverHalts c5510M c5510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5510t_closed)⟩
noncomputable def c5511M : Machine 4 := unpackMachine4 21890255497
noncomputable def c5511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd33340f1c3c40cd03f30fc00c003cc0f3031
noncomputable def c5511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc0330ffc3f0fcb3f2cf34fcd33c8ff2
noncomputable def c5511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5511tl c5511tr
noncomputable def c5511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5511t⟩
theorem c5511tl_closed : every (GhostNGram.checkLocal c5511M c5511S 1) c5511tl.values = true := by
  decide +kernel
theorem c5511tr_closed : every (GhostNGram.checkLocal c5511M c5511S 1) c5511tr.values = true := by
  decide +kernel
theorem c5511t_closed : every (GhostNGram.checkLocal c5511M c5511S 1) c5511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5511tl c5511tr (by decide +kernel) c5511tl_closed c5511tr_closed
noncomputable def c5511 : VerifiedNonhalting4 := ⟨c5511M,
  GhostNGram.check_neverHalts c5511M c5511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5511t_closed)⟩
noncomputable def c5512M : Machine 4 := unpackMachine4 21954255497
noncomputable def c5512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc3c40cdc3370fc00c003c03f00f1
noncomputable def c5512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff300cc3f33ff3f23f370320fc8ff2
noncomputable def c5512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c5512tl c5512tr
noncomputable def c5512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5512t⟩
theorem c5512tl_closed : every (GhostNGram.checkLocal c5512M c5512S 1) c5512tl.values = true := by
  decide +kernel
theorem c5512tr_closed : every (GhostNGram.checkLocal c5512M c5512S 1) c5512tr.values = true := by
  decide +kernel
theorem c5512t_closed : every (GhostNGram.checkLocal c5512M c5512S 1) c5512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c5512tl c5512tr (by decide +kernel) c5512tl_closed c5512tr_closed
noncomputable def c5512 : VerifiedNonhalting4 := ⟨c5512M,
  GhostNGram.check_neverHalts c5512M c5512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5512t_closed)⟩
noncomputable def c5513M : Machine 4 := unpackMachine4 22018255497
noncomputable def c5513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf340cdc3343cdc3f00f100c003c03f30f1
noncomputable def c5513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff300cc3f33fc0030fcb3f23fcb003
noncomputable def c5513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5513tl c5513tr
noncomputable def c5513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5513t⟩
theorem c5513tl_closed : every (GhostNGram.checkLocal c5513M c5513S 1) c5513tl.values = true := by
  decide +kernel
theorem c5513tr_closed : every (GhostNGram.checkLocal c5513M c5513S 1) c5513tr.values = true := by
  decide +kernel
theorem c5513t_closed : every (GhostNGram.checkLocal c5513M c5513S 1) c5513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5513tl c5513tr (by decide +kernel) c5513tl_closed c5513tr_closed
noncomputable def c5513 : VerifiedNonhalting4 := ⟨c5513M,
  GhostNGram.check_neverHalts c5513M c5513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5513t_closed)⟩
noncomputable def c5514M : Machine 4 := unpackMachine4 22594255497
noncomputable def c5514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff0fc8c33f0cc0cd0f340fc00c003c03c7c32
noncomputable def c5514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5514t⟩
theorem c5514t_closed : every (GhostNGram.checkLocal c5514M c5514S 1) c5514t.values = true := by
  decide +kernel
noncomputable def c5514 : VerifiedNonhalting4 := ⟨c5514M,
  GhostNGram.check_neverHalts c5514M c5514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5514t_closed)⟩
noncomputable def c5515M : Machine 4 := unpackMachine4 21765471257
noncomputable def c5515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff0fc800e03380cd0f3403100c000c03c40f2
noncomputable def c5515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5515t⟩
theorem c5515t_closed : every (GhostNGram.checkLocal c5515M c5515S 1) c5515t.values = true := by
  decide +kernel
noncomputable def c5515 : VerifiedNonhalting4 := ⟨c5515M,
  GhostNGram.check_neverHalts c5515M c5515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5515t_closed)⟩
noncomputable def c5516M : Machine 4 := unpackMachine4 21765471457
noncomputable def c5516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f203380f100c003c30c43cd
noncomputable def c5516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5516t⟩
theorem c5516t_closed : every (GhostNGram.checkLocal c5516M c5516S 1) c5516t.values = true := by
  decide +kernel
noncomputable def c5516 : VerifiedNonhalting4 := ⟨c5516M,
  GhostNGram.check_neverHalts c5516M c5516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5516t_closed)⟩
noncomputable def c5517M : Machine 4 := unpackMachine4 21832671217
noncomputable def c5517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3400d03340f100c303000c4cf1
noncomputable def c5517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc0330fc0ce03c83f200383ce
noncomputable def c5517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5517tl c5517tr
noncomputable def c5517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5517t⟩
theorem c5517tl_closed : every (GhostNGram.checkLocal c5517M c5517S 1) c5517tl.values = true := by
  decide +kernel
theorem c5517tr_closed : every (GhostNGram.checkLocal c5517M c5517S 1) c5517tr.values = true := by
  decide +kernel
theorem c5517t_closed : every (GhostNGram.checkLocal c5517M c5517S 1) c5517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5517tl c5517tr (by decide +kernel) c5517tl_closed c5517tr_closed
noncomputable def c5517 : VerifiedNonhalting4 := ⟨c5517M,
  GhostNGram.check_neverHalts c5517M c5517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5517t_closed)⟩
noncomputable def c5518M : Machine 4 := unpackMachine4 22472671217
noncomputable def c5518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcd00c83cdc334ccdcf370f1003403100c3c3003c40cd
noncomputable def c5518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffc338c3330fc00ec03b3f2c3c83f23fc80ce
noncomputable def c5518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5518tl c5518tr
noncomputable def c5518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5518t⟩
theorem c5518tl_closed : every (GhostNGram.checkLocal c5518M c5518S 1) c5518tl.values = true := by
  decide +kernel
theorem c5518tr_closed : every (GhostNGram.checkLocal c5518M c5518S 1) c5518tr.values = true := by
  decide +kernel
theorem c5518t_closed : every (GhostNGram.checkLocal c5518M c5518S 1) c5518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5518tl c5518tr (by decide +kernel) c5518tl_closed c5518tr_closed
noncomputable def c5518 : VerifiedNonhalting4 := ⟨c5518M,
  GhostNGram.check_neverHalts c5518M c5518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5518t_closed)⟩
noncomputable def c5519M : Machine 4 := unpackMachine4 21835871217
noncomputable def c5519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300ccff00380ce0f383cd00c80f100c303033c43f2
noncomputable def c5519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5519t⟩
theorem c5519t_closed : every (GhostNGram.checkLocal c5519M c5519S 1) c5519t.values = true := by
  decide +kernel
noncomputable def c5519 : VerifiedNonhalting4 := ⟨c5519M,
  GhostNGram.check_neverHalts c5519M c5519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5519t_closed)⟩
noncomputable def c5520M : Machine 4 := unpackMachine4 22475871217
noncomputable def c5520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320f373cd3f370f100c3c3003c4ccd
noncomputable def c5520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc338c3333ff00ecfc8ff200380ce
noncomputable def c5520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5520tl c5520tr
noncomputable def c5520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5520t⟩
theorem c5520tl_closed : every (GhostNGram.checkLocal c5520M c5520S 1) c5520tl.values = true := by
  decide +kernel
theorem c5520tr_closed : every (GhostNGram.checkLocal c5520M c5520S 1) c5520tr.values = true := by
  decide +kernel
theorem c5520t_closed : every (GhostNGram.checkLocal c5520M c5520S 1) c5520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5520tl c5520tr (by decide +kernel) c5520tl_closed c5520tr_closed
noncomputable def c5520 : VerifiedNonhalting4 := ⟨c5520M,
  GhostNGram.check_neverHalts c5520M c5520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5520t_closed)⟩
noncomputable def c5521M : Machine 4 := unpackMachine4 21775071217
noncomputable def c5521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff033803f0f3403003c43f2
noncomputable def c5521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5521t⟩
theorem c5521t_closed : every (GhostNGram.checkLocal c5521M c5521S 1) c5521t.values = true := by
  decide +kernel
noncomputable def c5521 : VerifiedNonhalting4 := ⟨c5521M,
  GhostNGram.check_neverHalts c5521M c5521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5521t_closed)⟩
noncomputable def c5522M : Machine 4 := unpackMachine4 21797471257
noncomputable def c5522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf340cdc334ccdc0c40f100c0c3030330f1
noncomputable def c5522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc0fec3fbc3f3fc803e33c83f2cfcb03e
noncomputable def c5522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5522tl c5522tr
noncomputable def c5522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5522t⟩
theorem c5522tl_closed : every (GhostNGram.checkLocal c5522M c5522S 1) c5522tl.values = true := by
  decide +kernel
theorem c5522tr_closed : every (GhostNGram.checkLocal c5522M c5522S 1) c5522tr.values = true := by
  decide +kernel
theorem c5522t_closed : every (GhostNGram.checkLocal c5522M c5522S 1) c5522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5522tl c5522tr (by decide +kernel) c5522tl_closed c5522tr_closed
noncomputable def c5522 : VerifiedNonhalting4 := ⟨c5522M,
  GhostNGram.check_neverHalts c5522M c5522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5522t_closed)⟩
noncomputable def c5523M : Machine 4 := unpackMachine4 21797471457
noncomputable def c5523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe33fc3f203f8cfef0c40f100c0c3cf0f03cd
noncomputable def c5523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5523t⟩
theorem c5523t_closed : every (GhostNGram.checkLocal c5523M c5523S 1) c5523t.values = true := by
  decide +kernel
noncomputable def c5523 : VerifiedNonhalting4 := ⟨c5523M,
  GhostNGram.check_neverHalts c5523M c5523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5523t_closed)⟩
noncomputable def c5524M : Machine 4 := unpackMachine4 21864671217
noncomputable def c5524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f34c0d33343cd03c70f100c303030c4cf1
noncomputable def c5524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fecff8c03c0f80fe0fcb3f23fcb0fe
noncomputable def c5524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5524tl c5524tr
noncomputable def c5524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5524t⟩
theorem c5524tl_closed : every (GhostNGram.checkLocal c5524M c5524S 1) c5524tl.values = true := by
  decide +kernel
theorem c5524tr_closed : every (GhostNGram.checkLocal c5524M c5524S 1) c5524tr.values = true := by
  decide +kernel
theorem c5524t_closed : every (GhostNGram.checkLocal c5524M c5524S 1) c5524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5524tl c5524tr (by decide +kernel) c5524tl_closed c5524tr_closed
noncomputable def c5524 : VerifiedNonhalting4 := ⟨c5524M,
  GhostNGram.check_neverHalts c5524M c5524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5524t_closed)⟩
noncomputable def c5525M : Machine 4 := unpackMachine4 22504671217
noncomputable def c5525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccd0f373cd03c70f100c3c3030c4c0d
noncomputable def c5525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc3f8c3333ff03e0fcb3f23fc80fe
noncomputable def c5525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5525tl c5525tr
noncomputable def c5525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5525t⟩
theorem c5525tl_closed : every (GhostNGram.checkLocal c5525M c5525S 1) c5525tl.values = true := by
  decide +kernel
theorem c5525tr_closed : every (GhostNGram.checkLocal c5525M c5525S 1) c5525tr.values = true := by
  decide +kernel
theorem c5525t_closed : every (GhostNGram.checkLocal c5525M c5525S 1) c5525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5525tl c5525tr (by decide +kernel) c5525tl_closed c5525tr_closed
noncomputable def c5525 : VerifiedNonhalting4 := ⟨c5525M,
  GhostNGram.check_neverHalts c5525M c5525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5525t_closed)⟩
noncomputable def c5526M : Machine 4 := unpackMachine4 21867871217
noncomputable def c5526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0f37c320fc8cf100c303003c7cf1
noncomputable def c5526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffef00c3fe03f8cfef3f8ffe
noncomputable def c5526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c5526tl c5526tr
noncomputable def c5526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5526t⟩
theorem c5526tl_closed : every (GhostNGram.checkLocal c5526M c5526S 1) c5526tl.values = true := by
  decide +kernel
theorem c5526tr_closed : every (GhostNGram.checkLocal c5526M c5526S 1) c5526tr.values = true := by
  decide +kernel
theorem c5526t_closed : every (GhostNGram.checkLocal c5526M c5526S 1) c5526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c5526tl c5526tr (by decide +kernel) c5526tl_closed c5526tr_closed
noncomputable def c5526 : VerifiedNonhalting4 := ⟨c5526M,
  GhostNGram.check_neverHalts c5526M c5526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5526t_closed)⟩
noncomputable def c5527M : Machine 4 := unpackMachine4 22507871217
noncomputable def c5527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd30c83cdcf34fcdc3c4ccd00c3c3003c7ccd
noncomputable def c5527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc0fec3fbc33ffcb03e0fcb3f23fc8c3e
noncomputable def c5527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5527tl c5527tr
noncomputable def c5527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5527t⟩
theorem c5527tl_closed : every (GhostNGram.checkLocal c5527M c5527S 1) c5527tl.values = true := by
  decide +kernel
theorem c5527tr_closed : every (GhostNGram.checkLocal c5527M c5527S 1) c5527tr.values = true := by
  decide +kernel
theorem c5527t_closed : every (GhostNGram.checkLocal c5527M c5527S 1) c5527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5527tl c5527tr (by decide +kernel) c5527tl_closed c5527tr_closed
noncomputable def c5527 : VerifiedNonhalting4 := ⟨c5527M,
  GhostNGram.check_neverHalts c5527M c5527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5527t_closed)⟩
noncomputable def c5528M : Machine 4 := unpackMachine4 21871071217
noncomputable def c5528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc3fe00f80fe300c0cd0f340f100c303033c43f2
noncomputable def c5528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5528t⟩
theorem c5528t_closed : every (GhostNGram.checkLocal c5528M c5528S 1) c5528t.values = true := by
  decide +kernel
noncomputable def c5528 : VerifiedNonhalting4 := ⟨c5528M,
  GhostNGram.check_neverHalts c5528M c5528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5528t_closed)⟩
noncomputable def c5529M : Machine 4 := unpackMachine4 22511071217
noncomputable def c5529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccd0f373cdc3c40cd00c3c3003c70cd
noncomputable def c5529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3330fccffc0f80fecfc8ff200fb0fe
noncomputable def c5529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5529tl c5529tr
noncomputable def c5529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5529t⟩
theorem c5529tl_closed : every (GhostNGram.checkLocal c5529M c5529S 1) c5529tl.values = true := by
  decide +kernel
theorem c5529tr_closed : every (GhostNGram.checkLocal c5529M c5529S 1) c5529tr.values = true := by
  decide +kernel
theorem c5529t_closed : every (GhostNGram.checkLocal c5529M c5529S 1) c5529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5529tl c5529tr (by decide +kernel) c5529tl_closed c5529tr_closed
noncomputable def c5529 : VerifiedNonhalting4 := ⟨c5529M,
  GhostNGram.check_neverHalts c5529M c5529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5529t_closed)⟩
noncomputable def c5530M : Machine 4 := unpackMachine4 21826311237
noncomputable def c5530tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ccbcf3203cc8c3cdf0f370f3200f3400f1c03c4c0cc000c3000cf033303cd
noncomputable def c5530tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3fcf3c30cf0f33c3fcf0f03f230fcbff32cfcc8ff3200fcbc3f2
noncomputable def c5530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c5530tl c5530tr
noncomputable def c5530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c5530t⟩
theorem c5530tl_closed : every (GhostNGram.checkLocal c5530M c5530S 2) c5530tl.values = true := by
  decide +kernel
theorem c5530tr_closed : every (GhostNGram.checkLocal c5530M c5530S 2) c5530tr.values = true := by
  decide +kernel
theorem c5530t_closed : every (GhostNGram.checkLocal c5530M c5530S 2) c5530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c5530tl c5530tr (by decide +kernel) c5530tl_closed c5530tr_closed
noncomputable def c5530 : VerifiedNonhalting4 := ⟨c5530M,
  GhostNGram.check_neverHalts c5530M c5530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5530t_closed)⟩
noncomputable def c5531M : Machine 4 := unpackMachine4 21826311337
noncomputable def c5531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcfc333fc3f20f34332330c0f1c3333ccc03003030c0f30cc300cd
noncomputable def c5531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5531t⟩
theorem c5531t_closed : every (GhostNGram.checkLocal c5531M c5531S 1) c5531t.values = true := by
  decide +kernel
noncomputable def c5531 : VerifiedNonhalting4 := ⟨c5531M,
  GhostNGram.check_neverHalts c5531M c5531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5531t_closed)⟩
noncomputable def c5532M : Machine 4 := unpackMachine4 21826311537
noncomputable def c5532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff330c3320fc8fc303c70fccff0ff000c0cf0c0f03cd
noncomputable def c5532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5532t⟩
theorem c5532t_closed : every (GhostNGram.checkLocal c5532M c5532S 1) c5532t.values = true := by
  decide +kernel
noncomputable def c5532 : VerifiedNonhalting4 := ⟨c5532M,
  GhostNGram.check_neverHalts c5532M c5532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5532t_closed)⟩
noncomputable def c5533M : Machine 4 := unpackMachine4 21826311597
noncomputable def c5533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fc8cc33f0c0f10f370fc00c303ccff0332
noncomputable def c5533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5533t⟩
theorem c5533t_closed : every (GhostNGram.checkLocal c5533M c5533S 1) c5533t.values = true := by
  decide +kernel
noncomputable def c5533 : VerifiedNonhalting4 := ⟨c5533M,
  GhostNGram.check_neverHalts c5533M c5533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5533t_closed)⟩
noncomputable def c5534M : Machine 4 := unpackMachine4 21973511217
noncomputable def c5534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcfc333ff3cecc3b0ce330c3f20f3433203c403030c0f30033700e
noncomputable def c5534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5534t⟩
theorem c5534t_closed : every (GhostNGram.checkLocal c5534M c5534S 1) c5534t.values = true := by
  decide +kernel
noncomputable def c5534 : VerifiedNonhalting4 := ⟨c5534M,
  GhostNGram.check_neverHalts c5534M c5534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5534t_closed)⟩
noncomputable def c5535M : Machine 4 := unpackMachine4 22005511217
noncomputable def c5535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff330f0fecff8fc30fc83cd0cc8ff000c0cf003c703e
noncomputable def c5535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5535t⟩
theorem c5535t_closed : every (GhostNGram.checkLocal c5535M c5535S 1) c5535t.values = true := by
  decide +kernel
noncomputable def c5535 : VerifiedNonhalting4 := ⟨c5535M,
  GhostNGram.check_neverHalts c5535M c5535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5535t_closed)⟩
noncomputable def c5536M : Machine 4 := unpackMachine4 22037511217
noncomputable def c5536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83cd0cc8cf100c033003c4ff1
noncomputable def c5536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccffcfff33f330cfc3c0ff0ff
noncomputable def c5536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c5536tl c5536tr
noncomputable def c5536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5536t⟩
theorem c5536tl_closed : every (GhostNGram.checkLocal c5536M c5536S 1) c5536tl.values = true := by
  decide +kernel
theorem c5536tr_closed : every (GhostNGram.checkLocal c5536M c5536S 1) c5536tr.values = true := by
  decide +kernel
theorem c5536t_closed : every (GhostNGram.checkLocal c5536M c5536S 1) c5536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c5536tl c5536tr (by decide +kernel) c5536tl_closed c5536tr_closed
noncomputable def c5536 : VerifiedNonhalting4 := ⟨c5536M,
  GhostNGram.check_neverHalts c5536M c5536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5536t_closed)⟩
noncomputable def c5537M : Machine 4 := unpackMachine4 22069511217
noncomputable def c5537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8ff10f34cf100c03f003c43f1
noncomputable def c5537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccffcfff03f0ff8cc33f0f0ff
noncomputable def c5537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5537tl c5537tr
noncomputable def c5537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5537t⟩
theorem c5537tl_closed : every (GhostNGram.checkLocal c5537M c5537S 1) c5537tl.values = true := by
  decide +kernel
theorem c5537tr_closed : every (GhostNGram.checkLocal c5537M c5537S 1) c5537tr.values = true := by
  decide +kernel
theorem c5537t_closed : every (GhostNGram.checkLocal c5537M c5537S 1) c5537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5537tl c5537tr (by decide +kernel) c5537tl_closed c5537tr_closed
noncomputable def c5537 : VerifiedNonhalting4 := ⟨c5537M,
  GhostNGram.check_neverHalts c5537M c5537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5537t_closed)⟩
noncomputable def c5538M : Machine 4 := unpackMachine4 22466311337
noncomputable def c5538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fc3f20f3433233cffccfc33cccf0300300030c0c3c300f1
noncomputable def c5538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5538t⟩
theorem c5538t_closed : every (GhostNGram.checkLocal c5538M c5538S 1) c5538t.values = true := by
  decide +kernel
noncomputable def c5538 : VerifiedNonhalting4 := ⟨c5538M,
  GhostNGram.check_neverHalts c5538M c5538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5538t_closed)⟩
noncomputable def c5539M : Machine 4 := unpackMachine4 22466311397
noncomputable def c5539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fcff30fc8cf330fc3cd03c40cdf330030f033f0cff30332
noncomputable def c5539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5539t⟩
theorem c5539t_closed : every (GhostNGram.checkLocal c5539M c5539S 1) c5539t.values = true := by
  decide +kernel
noncomputable def c5539 : VerifiedNonhalting4 := ⟨c5539M,
  GhostNGram.check_neverHalts c5539M c5539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5539t_closed)⟩
noncomputable def c5540M : Machine 4 := unpackMachine4 22466311537
noncomputable def c5540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c03f0f0f3cfc
noncomputable def c5540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333fc3f20fc43cd0cc8cf3
noncomputable def c5540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5540tl c5540tr
noncomputable def c5540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5540t⟩
theorem c5540tl_closed : every (GhostNGram.checkLocal c5540M c5540S 1) c5540tl.values = true := by
  decide +kernel
theorem c5540tr_closed : every (GhostNGram.checkLocal c5540M c5540S 1) c5540tr.values = true := by
  decide +kernel
theorem c5540t_closed : every (GhostNGram.checkLocal c5540M c5540S 1) c5540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5540tl c5540tr (by decide +kernel) c5540tl_closed c5540tr_closed
noncomputable def c5540 : VerifiedNonhalting4 := ⟨c5540M,
  GhostNGram.check_neverHalts c5540M c5540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5540t_closed)⟩
noncomputable def c5541M : Machine 4 := unpackMachine4 22466311597
noncomputable def c5541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fc8cf33fcc0f10f37cfc00c3c3cfff0332
noncomputable def c5541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5541t⟩
theorem c5541t_closed : every (GhostNGram.checkLocal c5541M c5541S 1) c5541t.values = true := by
  decide +kernel
noncomputable def c5541 : VerifiedNonhalting4 := ⟨c5541M,
  GhostNGram.check_neverHalts c5541M c5541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5541t_closed)⟩
noncomputable def c5542M : Machine 4 := unpackMachine4 22565511217
noncomputable def c5542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f340f1f034ccdf3c0ff000c3c3033c3ff0
noncomputable def c5542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccf33fcccff30f833eff343320fc8f3e
noncomputable def c5542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5542tl c5542tr
noncomputable def c5542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5542t⟩
theorem c5542tl_closed : every (GhostNGram.checkLocal c5542M c5542S 1) c5542tl.values = true := by
  decide +kernel
theorem c5542tr_closed : every (GhostNGram.checkLocal c5542M c5542S 1) c5542tr.values = true := by
  decide +kernel
theorem c5542t_closed : every (GhostNGram.checkLocal c5542M c5542S 1) c5542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5542tl c5542tr (by decide +kernel) c5542tl_closed c5542tr_closed
noncomputable def c5542 : VerifiedNonhalting4 := ⟨c5542M,
  GhostNGram.check_neverHalts c5542M c5542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5542t_closed)⟩
noncomputable def c5543M : Machine 4 := unpackMachine4 22661511217
noncomputable def c5543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33233343cd3f340f100c00f00fc03f1
noncomputable def c5543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0c38cf33fcccff
noncomputable def c5543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5543tl c5543tr
noncomputable def c5543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5543t⟩
theorem c5543tl_closed : every (GhostNGram.checkLocal c5543M c5543S 1) c5543tl.values = true := by
  decide +kernel
theorem c5543tr_closed : every (GhostNGram.checkLocal c5543M c5543S 1) c5543tr.values = true := by
  decide +kernel
theorem c5543t_closed : every (GhostNGram.checkLocal c5543M c5543S 1) c5543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5543tl c5543tr (by decide +kernel) c5543tl_closed c5543tr_closed
noncomputable def c5543 : VerifiedNonhalting4 := ⟨c5543M,
  GhostNGram.check_neverHalts c5543M c5543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5543t_closed)⟩
noncomputable def c5544M : Machine 4 := unpackMachine4 22677511217
noncomputable def c5544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f3fcfc3f33fc30e0cc83f20f3403003c4ccd3f34cf3
noncomputable def c5544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5544t⟩
theorem c5544t_closed : every (GhostNGram.checkLocal c5544M c5544S 1) c5544t.values = true := by
  decide +kernel
noncomputable def c5544 : VerifiedNonhalting4 := ⟨c5544M,
  GhostNGram.check_neverHalts c5544M c5544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5544t_closed)⟩
noncomputable def c5545M : Machine 4 := unpackMachine4 22709511217
noncomputable def c5545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20f34fcd0cc83f100c00f003c4ccd
noncomputable def c5545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f33ccff3f0fccff
noncomputable def c5545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c5545tl c5545tr
noncomputable def c5545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5545t⟩
theorem c5545tl_closed : every (GhostNGram.checkLocal c5545M c5545S 1) c5545tl.values = true := by
  decide +kernel
theorem c5545tr_closed : every (GhostNGram.checkLocal c5545M c5545S 1) c5545tr.values = true := by
  decide +kernel
theorem c5545t_closed : every (GhostNGram.checkLocal c5545M c5545S 1) c5545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c5545tl c5545tr (by decide +kernel) c5545tl_closed c5545tr_closed
noncomputable def c5545 : VerifiedNonhalting4 := ⟨c5545M,
  GhostNGram.check_neverHalts c5545M c5545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5545t_closed)⟩
noncomputable def c5546M : Machine 4 := unpackMachine4 21954319217
noncomputable def c5546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc30330fccff0f340f200c00f103343f2
noncomputable def c5546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5546t⟩
theorem c5546t_closed : every (GhostNGram.checkLocal c5546M c5546S 1) c5546t.values = true := by
  decide +kernel
noncomputable def c5546 : VerifiedNonhalting4 := ⟨c5546M,
  GhostNGram.check_neverHalts c5546M c5546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5546t_closed)⟩
noncomputable def c5547M : Machine 4 := unpackMachine4 22594319217
noncomputable def c5547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fc33f33fcff233c83f20f3403003c4ccd3f34333
noncomputable def c5547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5547t⟩
theorem c5547t_closed : every (GhostNGram.checkLocal c5547M c5547S 1) c5547t.values = true := by
  decide +kernel
noncomputable def c5547 : VerifiedNonhalting4 := ⟨c5547M,
  GhostNGram.check_neverHalts c5547M c5547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5547t_closed)⟩
noncomputable def c5548M : Machine 4 := unpackMachine4 22658319217
noncomputable def c5548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fc33f33fccf30fc83330f3403003c4ccd3f34ff3
noncomputable def c5548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5548t⟩
theorem c5548t_closed : every (GhostNGram.checkLocal c5548M c5548S 1) c5548t.values = true := by
  decide +kernel
noncomputable def c5548 : VerifiedNonhalting4 := ⟨c5548M,
  GhostNGram.check_neverHalts c5548M c5548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5548t_closed)⟩
noncomputable def c5549M : Machine 4 := unpackMachine4 21762335237
noncomputable def c5549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffff233ff3f2fff43f23fcb3fdc3c43fdf330030c030ccc03c4ffd
noncomputable def c5549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5549t⟩
theorem c5549t_closed : every (GhostNGram.checkLocal c5549M c5549S 1) c5549t.values = true := by
  decide +kernel
noncomputable def c5549 : VerifiedNonhalting4 := ⟨c5549M,
  GhostNGram.check_neverHalts c5549M c5549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5549t_closed)⟩
noncomputable def c5550M : Machine 4 := unpackMachine4 21765535277
noncomputable def c5550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff00e33fcff20fcb3f2ffc8ffd0ff73fd03c40303333cccc3c7ffd
noncomputable def c5550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5550t⟩
theorem c5550t_closed : every (GhostNGram.checkLocal c5550M c5550S 1) c5550t.values = true := by
  decide +kernel
noncomputable def c5550 : VerifiedNonhalting4 := ⟨c5550M,
  GhostNGram.check_neverHalts c5550M c5550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5550t_closed)⟩
noncomputable def c5551M : Machine 4 := unpackMachine4 21813535277
noncomputable def c5551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2c0f80f100c0cf033303fd
noncomputable def c5551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5551t⟩
theorem c5551t_closed : every (GhostNGram.checkLocal c5551M c5551S 1) c5551t.values = true := by
  decide +kernel
noncomputable def c5551 : VerifiedNonhalting4 := ⟨c5551M,
  GhostNGram.check_neverHalts c5551M c5551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5551t_closed)⟩
noncomputable def c5552M : Machine 4 := unpackMachine4 21816735277
noncomputable def c5552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffcff8cffc3f83f2c0f83fe3fc4cf10fc4fcc00c0ccc03c43fd
noncomputable def c5552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5552t⟩
theorem c5552t_closed : every (GhostNGram.checkLocal c5552M c5552S 1) c5552t.values = true := by
  decide +kernel
noncomputable def c5552 : VerifiedNonhalting4 := ⟨c5552M,
  GhostNGram.check_neverHalts c5552M c5552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5552t_closed)⟩
noncomputable def c5553M : Machine 4 := unpackMachine4 21765535297
noncomputable def c5553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303f33fc3f20f3803f03c4cf100c00cc33303fd
noncomputable def c5553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5553t⟩
theorem c5553t_closed : every (GhostNGram.checkLocal c5553M c5553S 1) c5553t.values = true := by
  decide +kernel
noncomputable def c5553 : VerifiedNonhalting4 := ⟨c5553M,
  GhostNGram.check_neverHalts c5553M c5553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5553t_closed)⟩
noncomputable def c5554M : Machine 4 := unpackMachine4 21775135297
noncomputable def c5554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f13fc40f100c0ccc3f30cf1
noncomputable def c5554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3ffcfff0ff0f3b03f03fccff
noncomputable def c5554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5554tl c5554tr
noncomputable def c5554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5554t⟩
theorem c5554tl_closed : every (GhostNGram.checkLocal c5554M c5554S 1) c5554tl.values = true := by
  decide +kernel
theorem c5554tr_closed : every (GhostNGram.checkLocal c5554M c5554S 1) c5554tr.values = true := by
  decide +kernel
theorem c5554t_closed : every (GhostNGram.checkLocal c5554M c5554S 1) c5554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5554tl c5554tr (by decide +kernel) c5554tl_closed c5554tr_closed
noncomputable def c5554 : VerifiedNonhalting4 := ⟨c5554M,
  GhostNGram.check_neverHalts c5554M c5554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5554t_closed)⟩
noncomputable def c5555M : Machine 4 := unpackMachine4 21781535297
noncomputable def c5555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccffcfff33f0f3b03fc3fc3fd33c4ff13f300300cc0ccc03c43f2
noncomputable def c5555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5555t⟩
theorem c5555t_closed : every (GhostNGram.checkLocal c5555M c5555S 1) c5555t.values = true := by
  decide +kernel
noncomputable def c5555 : VerifiedNonhalting4 := ⟨c5555M,
  GhostNGram.check_neverHalts c5555M c5555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5555t_closed)⟩
noncomputable def c5556M : Machine 4 := unpackMachine4 21797535297
noncomputable def c5556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc83fec0fccf100c0ccc03c43fd
noncomputable def c5556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5556t⟩
theorem c5556t_closed : every (GhostNGram.checkLocal c5556M c5556S 1) c5556t.values = true := by
  decide +kernel
noncomputable def c5556 : VerifiedNonhalting4 := ⟨c5556M,
  GhostNGram.check_neverHalts c5556M c5556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5556t_closed)⟩
noncomputable def c5557M : Machine 4 := unpackMachine4 21807135297
noncomputable def c5557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc83fec0fccf100c0ccc03c43fd
noncomputable def c5557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5557t⟩
theorem c5557t_closed : every (GhostNGram.checkLocal c5557M c5557S 1) c5557t.values = true := by
  decide +kernel
noncomputable def c5557 : VerifiedNonhalting4 := ⟨c5557M,
  GhostNGram.check_neverHalts c5557M c5557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5557t_closed)⟩
noncomputable def c5558M : Machine 4 := unpackMachine4 21813535297
noncomputable def c5558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccffcfff03f0fc83fec3fcff133c43f13f300300fc0ccc03c43fd
noncomputable def c5558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5558t⟩
theorem c5558t_closed : every (GhostNGram.checkLocal c5558M c5558S 1) c5558t.values = true := by
  decide +kernel
noncomputable def c5558 : VerifiedNonhalting4 := ⟨c5558M,
  GhostNGram.check_neverHalts c5558M c5558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5558t_closed)⟩
noncomputable def c5559M : Machine 4 := unpackMachine4 21816735297
noncomputable def c5559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33ff3ffc0fc3f20ffb0ff3fc4cf10fc4fcc00c0ccc03c43fd
noncomputable def c5559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5559t⟩
theorem c5559t_closed : every (GhostNGram.checkLocal c5559M c5559S 1) c5559t.values = true := by
  decide +kernel
noncomputable def c5559 : VerifiedNonhalting4 := ⟨c5559M,
  GhostNGram.check_neverHalts c5559M c5559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5559t_closed)⟩
noncomputable def c5560M : Machine 4 := unpackMachine4 21819935297
noncomputable def c5560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffcfffc3fc3fec0fccff0ff4cf13fc4fcc00c0ccc03c43f2
noncomputable def c5560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5560t⟩
theorem c5560t_closed : every (GhostNGram.checkLocal c5560M c5560S 1) c5560t.values = true := by
  decide +kernel
noncomputable def c5560 : VerifiedNonhalting4 := ⟨c5560M,
  GhostNGram.check_neverHalts c5560M c5560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5560t_closed)⟩
noncomputable def c5561M : Machine 4 := unpackMachine4 21791135457
noncomputable def c5561tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c5561tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc40f1f3c7c31f3f0ffcfff3f31
noncomputable def c5561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c5561tll c5561tlr
noncomputable def c5561trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8ffdfff7cfdfcf40fd33f43fd
noncomputable def c5561trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffff3f33fc33ff338fceff38f3f
noncomputable def c5561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c5561trl c5561trr
noncomputable def c5561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c5561tl c5561tr
noncomputable def c5561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5561t⟩
theorem c5561tll_closed : every (GhostNGram.checkLocal c5561M c5561S 1) c5561tll.values = true := by
  decide +kernel
theorem c5561tlr_closed : every (GhostNGram.checkLocal c5561M c5561S 1) c5561tlr.values = true := by
  decide +kernel
theorem c5561tl_closed : every (GhostNGram.checkLocal c5561M c5561S 1) c5561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c5561tll c5561tlr (by decide +kernel) c5561tll_closed c5561tlr_closed
theorem c5561trl_closed : every (GhostNGram.checkLocal c5561M c5561S 1) c5561trl.values = true := by
  decide +kernel
theorem c5561trr_closed : every (GhostNGram.checkLocal c5561M c5561S 1) c5561trr.values = true := by
  decide +kernel
theorem c5561tr_closed : every (GhostNGram.checkLocal c5561M c5561S 1) c5561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c5561trl c5561trr (by decide +kernel) c5561trl_closed c5561trr_closed
theorem c5561t_closed : every (GhostNGram.checkLocal c5561M c5561S 1) c5561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c5561tl c5561tr (by decide +kernel) c5561tl_closed c5561tr_closed
noncomputable def c5561 : VerifiedNonhalting4 := ⟨c5561M,
  GhostNGram.check_neverHalts c5561M c5561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5561t_closed)⟩
noncomputable def c5562M : Machine 4 := unpackMachine4 21823135457
noncomputable def c5562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0f7ffcf0c40f133f3cfc00c3c30f0f0ffc
noncomputable def c5562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcfe33fc3fffff43f2f3f43fd3ff4cfe
noncomputable def c5562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5562tl c5562tr
noncomputable def c5562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5562t⟩
theorem c5562tl_closed : every (GhostNGram.checkLocal c5562M c5562S 1) c5562tl.values = true := by
  decide +kernel
theorem c5562tr_closed : every (GhostNGram.checkLocal c5562M c5562S 1) c5562tr.values = true := by
  decide +kernel
theorem c5562t_closed : every (GhostNGram.checkLocal c5562M c5562S 1) c5562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5562tl c5562tr (by decide +kernel) c5562tl_closed c5562tr_closed
noncomputable def c5562 : VerifiedNonhalting4 := ⟨c5562M,
  GhostNGram.check_neverHalts c5562M c5562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5562t_closed)⟩
noncomputable def c5563M : Machine 4 := unpackMachine4 21765535477
noncomputable def c5563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd3ff7cf1c3c4cf10ff4cfcf3f00fc00c3030c3f00f1
noncomputable def c5563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffcf38fceff38c0ef038ff20fcb3f2ffc83ce
noncomputable def c5563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5563tl c5563tr
noncomputable def c5563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5563t⟩
theorem c5563tl_closed : every (GhostNGram.checkLocal c5563M c5563S 1) c5563tl.values = true := by
  decide +kernel
theorem c5563tr_closed : every (GhostNGram.checkLocal c5563M c5563S 1) c5563tr.values = true := by
  decide +kernel
theorem c5563t_closed : every (GhostNGram.checkLocal c5563M c5563S 1) c5563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5563tl c5563tr (by decide +kernel) c5563tl_closed c5563tr_closed
noncomputable def c5563 : VerifiedNonhalting4 := ⟨c5563M,
  GhostNGram.check_neverHalts c5563M c5563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5563t_closed)⟩
noncomputable def c5564M : Machine 4 := unpackMachine4 21813535477
noncomputable def c5564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c403033f03fd
noncomputable def c5564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5564t⟩
theorem c5564t_closed : every (GhostNGram.checkLocal c5564M c5564S 1) c5564t.values = true := by
  decide +kernel
noncomputable def c5564 : VerifiedNonhalting4 := ⟨c5564M,
  GhostNGram.check_neverHalts c5564M c5564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5564t_closed)⟩
noncomputable def c5565M : Machine 4 := unpackMachine4 21819935477
noncomputable def c5565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ffbcfe0ffbffef0f83fd0fc8ffc00c0cfc03c4cfe
noncomputable def c5565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5565t⟩
theorem c5565t_closed : every (GhostNGram.checkLocal c5565M c5565S 1) c5565t.values = true := by
  decide +kernel
noncomputable def c5565 : VerifiedNonhalting4 := ⟨c5565M,
  GhostNGram.check_neverHalts c5565M c5565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5565t_closed)⟩
noncomputable def c5566M : Machine 4 := unpackMachine4 21823135477
noncomputable def c5566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c403033f03fd
noncomputable def c5566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5566t⟩
theorem c5566t_closed : every (GhostNGram.checkLocal c5566M c5566S 1) c5566t.values = true := by
  decide +kernel
noncomputable def c5566 : VerifiedNonhalting4 := ⟨c5566M,
  GhostNGram.check_neverHalts c5566M c5566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5566t_closed)⟩
noncomputable def c5567M : Machine 4 := unpackMachine4 21954335497
noncomputable def c5567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf3f00f100c3c3c33f30f1
noncomputable def c5567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccff3fcbff2c0c83f2cfc8c03
noncomputable def c5567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5567tl c5567tr
noncomputable def c5567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5567t⟩
theorem c5567tl_closed : every (GhostNGram.checkLocal c5567M c5567S 1) c5567tl.values = true := by
  decide +kernel
theorem c5567tr_closed : every (GhostNGram.checkLocal c5567M c5567S 1) c5567tr.values = true := by
  decide +kernel
theorem c5567t_closed : every (GhostNGram.checkLocal c5567M c5567S 1) c5567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5567tl c5567tr (by decide +kernel) c5567tl_closed c5567tr_closed
noncomputable def c5567 : VerifiedNonhalting4 := ⟨c5567M,
  GhostNGram.check_neverHalts c5567M c5567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5567t_closed)⟩
noncomputable def c5568M : Machine 4 := unpackMachine4 22018335497
noncomputable def c5568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf3f00f100c3c3c33f30f1
noncomputable def c5568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccffffc80030fcb3f23fcb003
noncomputable def c5568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5568tl c5568tr
noncomputable def c5568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5568t⟩
theorem c5568tl_closed : every (GhostNGram.checkLocal c5568M c5568S 1) c5568tl.values = true := by
  decide +kernel
theorem c5568tr_closed : every (GhostNGram.checkLocal c5568M c5568S 1) c5568tr.values = true := by
  decide +kernel
theorem c5568t_closed : every (GhostNGram.checkLocal c5568M c5568S 1) c5568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5568tl c5568tr (by decide +kernel) c5568tl_closed c5568tr_closed
noncomputable def c5568 : VerifiedNonhalting4 := ⟨c5568M,
  GhostNGram.check_neverHalts c5568M c5568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5568t_closed)⟩
noncomputable def c5569M : Machine 4 := unpackMachine4 22338335497
noncomputable def c5569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff00c3fd0fc8c3f33f40f103f7c3c00c0c3c33f3cfd
noncomputable def c5569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5569t⟩
theorem c5569t_closed : every (GhostNGram.checkLocal c5569M c5569S 1) c5569t.values = true := by
  decide +kernel
noncomputable def c5569 : VerifiedNonhalting4 := ⟨c5569M,
  GhostNGram.check_neverHalts c5569M c5569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5569t_closed)⟩
noncomputable def c5570M : Machine 4 := unpackMachine4 22594335497
noncomputable def c5570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff0c83f2f0cccfdf3f4cfc00c3c3c03c43fd
noncomputable def c5570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5570t⟩
theorem c5570t_closed : every (GhostNGram.checkLocal c5570M c5570S 1) c5570t.values = true := by
  decide +kernel
noncomputable def c5570 : VerifiedNonhalting4 := ⟨c5570M,
  GhostNGram.check_neverHalts c5570M c5570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5570t_closed)⟩
noncomputable def c5571M : Machine 4 := unpackMachine4 22978335497
noncomputable def c5571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff0fc8ffdfff7c33f3f40f133f4cfc00c3c3cf3f03fd
noncomputable def c5571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5571t⟩
theorem c5571t_closed : every (GhostNGram.checkLocal c5571M c5571S 1) c5571t.values = true := by
  decide +kernel
noncomputable def c5571 : VerifiedNonhalting4 := ⟨c5571M,
  GhostNGram.check_neverHalts c5571M c5571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5571t_closed)⟩
noncomputable def c5572M : Machine 4 := unpackMachine4 21835943217
noncomputable def c5572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcbffd00cb3fdf3f43fd3ff7c3d33c7cf103c4030c0c3c31c3c4cfd
noncomputable def c5572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff300ccff3f383cecf3bfce33380cec33800e3fcbff2c03bcce
noncomputable def c5572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5572tl c5572tr
noncomputable def c5572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5572t⟩
theorem c5572tl_closed : every (GhostNGram.checkLocal c5572M c5572S 1) c5572tl.values = true := by
  decide +kernel
theorem c5572tr_closed : every (GhostNGram.checkLocal c5572M c5572S 1) c5572tr.values = true := by
  decide +kernel
theorem c5572t_closed : every (GhostNGram.checkLocal c5572M c5572S 1) c5572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5572tl c5572tr (by decide +kernel) c5572tl_closed c5572tr_closed
noncomputable def c5572 : VerifiedNonhalting4 := ⟨c5572M,
  GhostNGram.check_neverHalts c5572M c5572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5572t_closed)⟩
noncomputable def c5573M : Machine 4 := unpackMachine4 22475943217
noncomputable def c5573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fd03c70f100c3c30f0c7c3d
noncomputable def c5573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcccef338c333fcbff200c83f2cfcb00e
noncomputable def c5573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5573tl c5573tr
noncomputable def c5573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5573t⟩
theorem c5573tl_closed : every (GhostNGram.checkLocal c5573M c5573S 1) c5573tl.values = true := by
  decide +kernel
theorem c5573tr_closed : every (GhostNGram.checkLocal c5573M c5573S 1) c5573tr.values = true := by
  decide +kernel
theorem c5573t_closed : every (GhostNGram.checkLocal c5573M c5573S 1) c5573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5573tl c5573tr (by decide +kernel) c5573tl_closed c5573tr_closed
noncomputable def c5573 : VerifiedNonhalting4 := ⟨c5573M,
  GhostNGram.check_neverHalts c5573M c5573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5573t_closed)⟩
noncomputable def c5574M : Machine 4 := unpackMachine4 21781543277
noncomputable def c5574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f4c3df0f70fd03c7f0cf0c730c00c030c3c330f1
noncomputable def c5574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff33bff23338c3fcfcb0f20fcbffdcff4ffd03c8ff2
noncomputable def c5574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5574tl c5574tr
noncomputable def c5574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5574t⟩
theorem c5574tl_closed : every (GhostNGram.checkLocal c5574M c5574S 1) c5574tl.values = true := by
  decide +kernel
theorem c5574tr_closed : every (GhostNGram.checkLocal c5574M c5574S 1) c5574tr.values = true := by
  decide +kernel
theorem c5574t_closed : every (GhostNGram.checkLocal c5574M c5574S 1) c5574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5574tl c5574tr (by decide +kernel) c5574tl_closed c5574tr_closed
noncomputable def c5574 : VerifiedNonhalting4 := ⟨c5574M,
  GhostNGram.check_neverHalts c5574M c5574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5574t_closed)⟩
noncomputable def c5575M : Machine 4 := unpackMachine4 21781543377
noncomputable def c5575tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff13c0f7fcf1003c7f0f1fcfc7fc31fccc43f0c000c0330cfc0c7ff31
noncomputable def c5575tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff0f3fcf3ce3c338fcce3ff3803fd00fc830fd3ccf4ff3d0f3f40c0e
noncomputable def c5575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c5575tl c5575tr
noncomputable def c5575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c5575t⟩
theorem c5575tl_closed : every (GhostNGram.checkLocal c5575M c5575S 2) c5575tl.values = true := by
  decide +kernel
theorem c5575tr_closed : every (GhostNGram.checkLocal c5575M c5575S 2) c5575tr.values = true := by
  decide +kernel
theorem c5575t_closed : every (GhostNGram.checkLocal c5575M c5575S 2) c5575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c5575tl c5575tr (by decide +kernel) c5575tl_closed c5575tr_closed
noncomputable def c5575 : VerifiedNonhalting4 := ⟨c5575M,
  GhostNGram.check_neverHalts c5575M c5575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5575t_closed)⟩
noncomputable def c5576M : Machine 4 := unpackMachine4 21781543397
noncomputable def c5576tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff13c0f7fcf1003c7f0f1fcfc7fc31fccc43f0c000c0330cfc0c7ff31
noncomputable def c5576tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff0f3fcffce3f338f3ce030fc03fd00fc830fd3ccf4ff3d0f3f4f0ce
noncomputable def c5576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c5576tl c5576tr
noncomputable def c5576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c5576t⟩
theorem c5576tl_closed : every (GhostNGram.checkLocal c5576M c5576S 2) c5576tl.values = true := by
  decide +kernel
theorem c5576tr_closed : every (GhostNGram.checkLocal c5576M c5576S 2) c5576tr.values = true := by
  decide +kernel
theorem c5576t_closed : every (GhostNGram.checkLocal c5576M c5576S 2) c5576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c5576tl c5576tr (by decide +kernel) c5576tl_closed c5576tr_closed
noncomputable def c5576 : VerifiedNonhalting4 := ⟨c5576M,
  GhostNGram.check_neverHalts c5576M c5576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5576t_closed)⟩
noncomputable def c5577M : Machine 4 := unpackMachine4 21781543477
noncomputable def c5577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1f0f7f3c00c033c3cf3c31
noncomputable def c5577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffccef0fc3f20ff4cf2f3c8cce
noncomputable def c5577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5577tl c5577tr
noncomputable def c5577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5577t⟩
theorem c5577tl_closed : every (GhostNGram.checkLocal c5577M c5577S 1) c5577tl.values = true := by
  decide +kernel
theorem c5577tr_closed : every (GhostNGram.checkLocal c5577M c5577S 1) c5577tr.values = true := by
  decide +kernel
theorem c5577t_closed : every (GhostNGram.checkLocal c5577M c5577S 1) c5577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5577tl c5577tr (by decide +kernel) c5577tl_closed c5577tr_closed
noncomputable def c5577 : VerifiedNonhalting4 := ⟨c5577M,
  GhostNGram.check_neverHalts c5577M c5577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5577t_closed)⟩
noncomputable def c5578M : Machine 4 := unpackMachine4 21781543597
noncomputable def c5578tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c403f1fc0c400f1fc3c43f3c3fcf0f33c000c0333cfccf3ff3c
noncomputable def c5578tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fd0f3f7ff3d0c3f4f0fd3ccf7f33dfffc4f03dfc0f4ff3d
noncomputable def c5578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c5578tll c5578tlr
noncomputable def c5578trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc8f0ce3fff7fffd00fcbf3fd03ff433fdff3f403fd3cff43ffd
noncomputable def c5578trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc3cff3f3fffcfffff3830ff3cf3bf3ce3ff380cff
noncomputable def c5578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c5578trl c5578trr
noncomputable def c5578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c5578tl c5578tr
noncomputable def c5578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c5578t⟩
theorem c5578tll_closed : every (GhostNGram.checkLocal c5578M c5578S 2) c5578tll.values = true := by
  decide +kernel
theorem c5578tlr_closed : every (GhostNGram.checkLocal c5578M c5578S 2) c5578tlr.values = true := by
  decide +kernel
theorem c5578tl_closed : every (GhostNGram.checkLocal c5578M c5578S 2) c5578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c5578tll c5578tlr (by decide +kernel) c5578tll_closed c5578tlr_closed
theorem c5578trl_closed : every (GhostNGram.checkLocal c5578M c5578S 2) c5578trl.values = true := by
  decide +kernel
theorem c5578trr_closed : every (GhostNGram.checkLocal c5578M c5578S 2) c5578trr.values = true := by
  decide +kernel
theorem c5578tr_closed : every (GhostNGram.checkLocal c5578M c5578S 2) c5578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c5578trl c5578trr (by decide +kernel) c5578trl_closed c5578trr_closed
theorem c5578t_closed : every (GhostNGram.checkLocal c5578M c5578S 2) c5578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c5578tl c5578tr (by decide +kernel) c5578tl_closed c5578tr_closed
noncomputable def c5578 : VerifiedNonhalting4 := ⟨c5578M,
  GhostNGram.check_neverHalts c5578M c5578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5578t_closed)⟩
noncomputable def c5579M : Machine 4 := unpackMachine4 22491943217
noncomputable def c5579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff7cfd0ff7f3dffc7c3d33f40f1f0c7f31f3c0030f0c3f30ffc3cf1
noncomputable def c5579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3333fffcef338fce30cff0e0c38f0e30380320fc800ef038cce
noncomputable def c5579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5579tl c5579tr
noncomputable def c5579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5579t⟩
theorem c5579tl_closed : every (GhostNGram.checkLocal c5579M c5579S 1) c5579tl.values = true := by
  decide +kernel
theorem c5579tr_closed : every (GhostNGram.checkLocal c5579M c5579S 1) c5579tr.values = true := by
  decide +kernel
theorem c5579t_closed : every (GhostNGram.checkLocal c5579M c5579S 1) c5579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5579tl c5579tr (by decide +kernel) c5579tl_closed c5579tr_closed
noncomputable def c5579 : VerifiedNonhalting4 := ⟨c5579M,
  GhostNGram.check_neverHalts c5579M c5579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5579t_closed)⟩
noncomputable def c5580M : Machine 4 := unpackMachine4 21791143217
noncomputable def c5580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f7f3df0f4f3d03f7cf1ffc7f3100c3c3103c4c3d
noncomputable def c5580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0cfcf3ffcffcce3f383f23ff7ffd333bfce
noncomputable def c5580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5580tl c5580tr
noncomputable def c5580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5580t⟩
theorem c5580tl_closed : every (GhostNGram.checkLocal c5580M c5580S 1) c5580tl.values = true := by
  decide +kernel
theorem c5580tr_closed : every (GhostNGram.checkLocal c5580M c5580S 1) c5580tr.values = true := by
  decide +kernel
theorem c5580t_closed : every (GhostNGram.checkLocal c5580M c5580S 1) c5580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5580tl c5580tr (by decide +kernel) c5580tl_closed c5580tr_closed
noncomputable def c5580 : VerifiedNonhalting4 := ⟨c5580M,
  GhostNGram.check_neverHalts c5580M c5580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5580t_closed)⟩
noncomputable def c5581M : Machine 4 := unpackMachine4 21867943217
noncomputable def c5581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf3c7c3d33f40f100c3030f0c4cf1
noncomputable def c5581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff3ffbffef00fcfe0fcbc3e33f83fe
noncomputable def c5581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5581tl c5581tr
noncomputable def c5581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5581t⟩
theorem c5581tl_closed : every (GhostNGram.checkLocal c5581M c5581S 1) c5581tl.values = true := by
  decide +kernel
theorem c5581tr_closed : every (GhostNGram.checkLocal c5581M c5581S 1) c5581tr.values = true := by
  decide +kernel
theorem c5581t_closed : every (GhostNGram.checkLocal c5581M c5581S 1) c5581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5581tl c5581tr (by decide +kernel) c5581tl_closed c5581tr_closed
noncomputable def c5581 : VerifiedNonhalting4 := ⟨c5581M,
  GhostNGram.check_neverHalts c5581M c5581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5581t_closed)⟩
noncomputable def c5582M : Machine 4 := unpackMachine4 22507943217
noncomputable def c5582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff3fbc33f0fbc320fc8cfef3f7c3d33f7c3100c3c3003c43fd
noncomputable def c5582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5582t⟩
theorem c5582t_closed : every (GhostNGram.checkLocal c5582M c5582S 1) c5582t.values = true := by
  decide +kernel
noncomputable def c5582 : VerifiedNonhalting4 := ⟨c5582M,
  GhostNGram.check_neverHalts c5582M c5582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5582t_closed)⟩
noncomputable def c5583M : Machine 4 := unpackMachine4 21813543397
noncomputable def c5583tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d033c7f3f1fffc7f031000c033cc0ff3000f1
noncomputable def c5583tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff3fff80f3f0c3fc03f20c3f43cfd00ff4f0fe
noncomputable def c5583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c5583tl c5583tr
noncomputable def c5583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c5583t⟩
theorem c5583tl_closed : every (GhostNGram.checkLocal c5583M c5583S 2) c5583tl.values = true := by
  decide +kernel
theorem c5583tr_closed : every (GhostNGram.checkLocal c5583M c5583S 2) c5583tr.values = true := by
  decide +kernel
theorem c5583t_closed : every (GhostNGram.checkLocal c5583M c5583S 2) c5583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c5583tl c5583tr (by decide +kernel) c5583tl_closed c5583tr_closed
noncomputable def c5583 : VerifiedNonhalting4 := ⟨c5583M,
  GhostNGram.check_neverHalts c5583M c5583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5583t_closed)⟩
noncomputable def c5584M : Machine 4 := unpackMachine4 21813543597
noncomputable def c5584tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3fd00ff433fd3c3f7f03d0c3f7f0fd03fc7f031003c4f3fc000c033fcfcff0f03d
noncomputable def c5584tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffc30ff0cffc3fff3c3f803f203fc8fffd03ff43ffdffff7f0fe
noncomputable def c5584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c5584tl c5584tr
noncomputable def c5584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c5584t⟩
theorem c5584tl_closed : every (GhostNGram.checkLocal c5584M c5584S 2) c5584tl.values = true := by
  decide +kernel
theorem c5584tr_closed : every (GhostNGram.checkLocal c5584M c5584S 2) c5584tr.values = true := by
  decide +kernel
theorem c5584t_closed : every (GhostNGram.checkLocal c5584M c5584S 2) c5584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c5584tl c5584tr (by decide +kernel) c5584tl_closed c5584tr_closed
noncomputable def c5584 : VerifiedNonhalting4 := ⟨c5584M,
  GhostNGram.check_neverHalts c5584M c5584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5584t_closed)⟩
noncomputable def c5585M : Machine 4 := unpackMachine4 21823143217
noncomputable def c5585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f43f100c3c3103c7c3d
noncomputable def c5585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffcfefff43f233f8cff
noncomputable def c5585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5585tl c5585tr
noncomputable def c5585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5585t⟩
theorem c5585tl_closed : every (GhostNGram.checkLocal c5585M c5585S 1) c5585tl.values = true := by
  decide +kernel
theorem c5585tr_closed : every (GhostNGram.checkLocal c5585M c5585S 1) c5585tr.values = true := by
  decide +kernel
theorem c5585t_closed : every (GhostNGram.checkLocal c5585M c5585S 1) c5585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5585tl c5585tr (by decide +kernel) c5585tl_closed c5585tr_closed
noncomputable def c5585 : VerifiedNonhalting4 := ⟨c5585M,
  GhostNGram.check_neverHalts c5585M c5585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5585t_closed)⟩
noncomputable def c5586M : Machine 4 := unpackMachine4 21765551457
noncomputable def c5586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffd30c40f100c003cc0f30f1
noncomputable def c5586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff333bcce33fc0cecfc8ff2ffcb0ce
noncomputable def c5586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5586tl c5586tr
noncomputable def c5586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5586t⟩
theorem c5586tl_closed : every (GhostNGram.checkLocal c5586M c5586S 1) c5586tl.values = true := by
  decide +kernel
theorem c5586tr_closed : every (GhostNGram.checkLocal c5586M c5586S 1) c5586tr.values = true := by
  decide +kernel
theorem c5586t_closed : every (GhostNGram.checkLocal c5586M c5586S 1) c5586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5586tl c5586tr (by decide +kernel) c5586tl_closed c5586tr_closed
noncomputable def c5586 : VerifiedNonhalting4 := ⟨c5586M,
  GhostNGram.check_neverHalts c5586M c5586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5586t_closed)⟩
noncomputable def c5587M : Machine 4 := unpackMachine4 21832751217
noncomputable def c5587tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f4cf1f3c40f100c3030c0c70f1
noncomputable def c5587tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ffdfff43fdc3f4cfdf3f73fd
noncomputable def c5587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c5587tll c5587tlr
noncomputable def c5587trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338c0ef038ff2f3c83f2cfcbff2
noncomputable def c5587trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fffce0f3b3ce3f3bc03
noncomputable def c5587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c5587trl c5587trr
noncomputable def c5587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c5587tl c5587tr
noncomputable def c5587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5587t⟩
theorem c5587tll_closed : every (GhostNGram.checkLocal c5587M c5587S 1) c5587tll.values = true := by
  decide +kernel
theorem c5587tlr_closed : every (GhostNGram.checkLocal c5587M c5587S 1) c5587tlr.values = true := by
  decide +kernel
theorem c5587tl_closed : every (GhostNGram.checkLocal c5587M c5587S 1) c5587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c5587tll c5587tlr (by decide +kernel) c5587tll_closed c5587tlr_closed
theorem c5587trl_closed : every (GhostNGram.checkLocal c5587M c5587S 1) c5587trl.values = true := by
  decide +kernel
theorem c5587trr_closed : every (GhostNGram.checkLocal c5587M c5587S 1) c5587trr.values = true := by
  decide +kernel
theorem c5587tr_closed : every (GhostNGram.checkLocal c5587M c5587S 1) c5587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c5587trl c5587trr (by decide +kernel) c5587trl_closed c5587trr_closed
theorem c5587t_closed : every (GhostNGram.checkLocal c5587M c5587S 1) c5587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c5587tl c5587tr (by decide +kernel) c5587tl_closed c5587tr_closed
noncomputable def c5587 : VerifiedNonhalting4 := ⟨c5587M,
  GhostNGram.check_neverHalts c5587M c5587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5587t_closed)⟩
noncomputable def c5588M : Machine 4 := unpackMachine4 22472751217
noncomputable def c5588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd30cb3fdf3f43fd3ff70f1c0f703100c3c3003c4cfd
noncomputable def c5588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff33bc33f0ffff2f03b3f2f3c83f23fc8cce
noncomputable def c5588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c5588tl c5588tr
noncomputable def c5588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5588t⟩
theorem c5588tl_closed : every (GhostNGram.checkLocal c5588M c5588S 1) c5588tl.values = true := by
  decide +kernel
theorem c5588tr_closed : every (GhostNGram.checkLocal c5588M c5588S 1) c5588tr.values = true := by
  decide +kernel
theorem c5588t_closed : every (GhostNGram.checkLocal c5588M c5588S 1) c5588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c5588tl c5588tr (by decide +kernel) c5588tl_closed c5588tr_closed
noncomputable def c5588 : VerifiedNonhalting4 := ⟨c5588M,
  GhostNGram.check_neverHalts c5588M c5588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5588t_closed)⟩
noncomputable def c5589M : Machine 4 := unpackMachine4 21835951217
noncomputable def c5589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff200c8ffdfff43f20ff4cf1f3c40f100c3030c3c73fd
noncomputable def c5589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fffcecf38fce300cccef3380ce003b00ec3383ce
noncomputable def c5589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5589tl c5589tr
noncomputable def c5589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5589t⟩
theorem c5589tl_closed : every (GhostNGram.checkLocal c5589M c5589S 1) c5589tl.values = true := by
  decide +kernel
theorem c5589tr_closed : every (GhostNGram.checkLocal c5589M c5589S 1) c5589tr.values = true := by
  decide +kernel
theorem c5589t_closed : every (GhostNGram.checkLocal c5589M c5589S 1) c5589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5589tl c5589tr (by decide +kernel) c5589tl_closed c5589tr_closed
noncomputable def c5589 : VerifiedNonhalting4 := ⟨c5589M,
  GhostNGram.check_neverHalts c5589M c5589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5589t_closed)⟩
noncomputable def c5590M : Machine 4 := unpackMachine4 22475951217
noncomputable def c5590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd00c83fdcff4ffdc3c4cfd00c3c3003c7cfd
noncomputable def c5590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcccef338c33ffcb00e0fcb3f23fcbc0e
noncomputable def c5590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5590tl c5590tr
noncomputable def c5590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5590t⟩
theorem c5590tl_closed : every (GhostNGram.checkLocal c5590M c5590S 1) c5590tl.values = true := by
  decide +kernel
theorem c5590tr_closed : every (GhostNGram.checkLocal c5590M c5590S 1) c5590tr.values = true := by
  decide +kernel
theorem c5590t_closed : every (GhostNGram.checkLocal c5590M c5590S 1) c5590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5590tl c5590tr (by decide +kernel) c5590tl_closed c5590tr_closed
noncomputable def c5590 : VerifiedNonhalting4 := ⟨c5590M,
  GhostNGram.check_neverHalts c5590M c5590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5590t_closed)⟩
noncomputable def c5591M : Machine 4 := unpackMachine4 21775151217
noncomputable def c5591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33383fd0fc83f100c00f133c4ff1
noncomputable def c5591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3ffcfff0ff3f3b03f03fccff
noncomputable def c5591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c5591tl c5591tr
noncomputable def c5591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5591t⟩
theorem c5591tl_closed : every (GhostNGram.checkLocal c5591M c5591S 1) c5591tl.values = true := by
  decide +kernel
theorem c5591tr_closed : every (GhostNGram.checkLocal c5591M c5591S 1) c5591tr.values = true := by
  decide +kernel
theorem c5591t_closed : every (GhostNGram.checkLocal c5591M c5591S 1) c5591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c5591tl c5591tr (by decide +kernel) c5591tl_closed c5591tr_closed
noncomputable def c5591 : VerifiedNonhalting4 := ⟨c5591M,
  GhostNGram.check_neverHalts c5591M c5591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5591t_closed)⟩
noncomputable def c5592M : Machine 4 := unpackMachine4 21848751217
noncomputable def c5592tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333d3ccf4f03dfc0f4033d3c3c7f0f1000c3c030003c4303d
noncomputable def c5592tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fdfcff7f0fd00ff433fdffcf430fd03cf43f3d3fcf4f0fd
noncomputable def c5592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c5592tll c5592tlr
noncomputable def c5592trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00e0c338f3f2fcfc8f00efc3c803f2fc0c830f23c3c833f2
noncomputable def c5592trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff03f0c3fcf0fffcf3bf003fc33833ce3cf38f03f
noncomputable def c5592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c5592trl c5592trr
noncomputable def c5592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c5592tl c5592tr
noncomputable def c5592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c5592t⟩
theorem c5592tll_closed : every (GhostNGram.checkLocal c5592M c5592S 2) c5592tll.values = true := by
  decide +kernel
theorem c5592tlr_closed : every (GhostNGram.checkLocal c5592M c5592S 2) c5592tlr.values = true := by
  decide +kernel
theorem c5592tl_closed : every (GhostNGram.checkLocal c5592M c5592S 2) c5592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c5592tll c5592tlr (by decide +kernel) c5592tll_closed c5592tlr_closed
theorem c5592trl_closed : every (GhostNGram.checkLocal c5592M c5592S 2) c5592trl.values = true := by
  decide +kernel
theorem c5592trr_closed : every (GhostNGram.checkLocal c5592M c5592S 2) c5592trr.values = true := by
  decide +kernel
theorem c5592tr_closed : every (GhostNGram.checkLocal c5592M c5592S 2) c5592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c5592trl c5592trr (by decide +kernel) c5592trl_closed c5592trr_closed
theorem c5592t_closed : every (GhostNGram.checkLocal c5592M c5592S 2) c5592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c5592tl c5592tr (by decide +kernel) c5592tl_closed c5592tr_closed
noncomputable def c5592 : VerifiedNonhalting4 := ⟨c5592M,
  GhostNGram.check_neverHalts c5592M c5592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5592t_closed)⟩
noncomputable def c5593M : Machine 4 := unpackMachine4 22488751217
noncomputable def c5593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f433d33f4c3d00c3c3003c7c3d
noncomputable def c5593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc33f0ffc0ef0c8cf20fc8cce
noncomputable def c5593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5593tl c5593tr
noncomputable def c5593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5593t⟩
theorem c5593tl_closed : every (GhostNGram.checkLocal c5593M c5593S 1) c5593tl.values = true := by
  decide +kernel
theorem c5593tr_closed : every (GhostNGram.checkLocal c5593M c5593S 1) c5593tr.values = true := by
  decide +kernel
theorem c5593t_closed : every (GhostNGram.checkLocal c5593M c5593S 1) c5593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5593tl c5593tr (by decide +kernel) c5593tl_closed c5593tr_closed
noncomputable def c5593 : VerifiedNonhalting4 := ⟨c5593M,
  GhostNGram.check_neverHalts c5593M c5593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5593t_closed)⟩
noncomputable def c5594M : Machine 4 := unpackMachine4 22491951217
noncomputable def c5594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83fd3ff4032f3c00f100c3c30fcc0cfd
noncomputable def c5594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffcce30ccf333c3bf0e303bc0e0c38cce
noncomputable def c5594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c5594tl c5594tr
noncomputable def c5594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5594t⟩
theorem c5594tl_closed : every (GhostNGram.checkLocal c5594M c5594S 1) c5594tl.values = true := by
  decide +kernel
theorem c5594tr_closed : every (GhostNGram.checkLocal c5594M c5594S 1) c5594tr.values = true := by
  decide +kernel
theorem c5594t_closed : every (GhostNGram.checkLocal c5594M c5594S 1) c5594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c5594tl c5594tr (by decide +kernel) c5594tl_closed c5594tr_closed
noncomputable def c5594 : VerifiedNonhalting4 := ⟨c5594M,
  GhostNGram.check_neverHalts c5594M c5594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5594t_closed)⟩
noncomputable def c5595M : Machine 4 := unpackMachine4 21797551257
noncomputable def c5595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff33fbc3f0fc8cf2f3cbc3ef3f40f133f7c0c00c3c30c0c43fd
noncomputable def c5595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5595t⟩
theorem c5595t_closed : every (GhostNGram.checkLocal c5595M c5595S 1) c5595t.values = true := by
  decide +kernel
noncomputable def c5595 : VerifiedNonhalting4 := ⟨c5595M,
  GhostNGram.check_neverHalts c5595M c5595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5595t_closed)⟩
noncomputable def c5596M : Machine 4 := unpackMachine4 21797551457
noncomputable def c5596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8cfef3f80f100c3c3cf0c43fd
noncomputable def c5596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5596t⟩
theorem c5596t_closed : every (GhostNGram.checkLocal c5596M c5596S 1) c5596t.values = true := by
  decide +kernel
noncomputable def c5596 : VerifiedNonhalting4 := ⟨c5596M,
  GhostNGram.check_neverHalts c5596M c5596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5596t_closed)⟩
noncomputable def c5597M : Machine 4 := unpackMachine4 21864751217
noncomputable def c5597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfd03c4cf100c3030f0c7cf1
noncomputable def c5597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff3ffbffef00fcfe0fcbc3e33f83fe
noncomputable def c5597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5597tl c5597tr
noncomputable def c5597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5597t⟩
theorem c5597tl_closed : every (GhostNGram.checkLocal c5597M c5597S 1) c5597tl.values = true := by
  decide +kernel
theorem c5597tr_closed : every (GhostNGram.checkLocal c5597M c5597S 1) c5597tr.values = true := by
  decide +kernel
theorem c5597t_closed : every (GhostNGram.checkLocal c5597M c5597S 1) c5597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5597tl c5597tr (by decide +kernel) c5597tl_closed c5597tr_closed
noncomputable def c5597 : VerifiedNonhalting4 := ⟨c5597M,
  GhostNGram.check_neverHalts c5597M c5597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5597t_closed)⟩
noncomputable def c5598M : Machine 4 := unpackMachine4 22504751217
noncomputable def c5598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff3fbc33f0fbc320fc8cfef3f7c3d33f7c3100c3c3003c43fd
noncomputable def c5598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5598t⟩
theorem c5598t_closed : every (GhostNGram.checkLocal c5598M c5598S 1) c5598t.values = true := by
  decide +kernel
noncomputable def c5598 : VerifiedNonhalting4 := ⟨c5598M,
  GhostNGram.check_neverHalts c5598M c5598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5598t_closed)⟩
noncomputable def c5599M : Machine 4 := unpackMachine4 21867951217
noncomputable def c5599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffffef00c3fe33fbcfe3ff83f20ff7c3233c4030c0c00f1f3c7c3e
noncomputable def c5599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5599t⟩
theorem c5599t_closed : every (GhostNGram.checkLocal c5599M c5599S 1) c5599t.values = true := by
  decide +kernel
noncomputable def c5599 : VerifiedNonhalting4 := ⟨c5599M,
  GhostNGram.check_neverHalts c5599M c5599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5599t_closed)⟩
noncomputable def c5600M : Machine 4 := unpackMachine4 22507951217
noncomputable def c5600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccff0fcbc3e33fbcfd0ff40f100c3c3033f7c32
noncomputable def c5600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5600t⟩
theorem c5600t_closed : every (GhostNGram.checkLocal c5600M c5600S 1) c5600t.values = true := by
  decide +kernel
noncomputable def c5600 : VerifiedNonhalting4 := ⟨c5600M,
  GhostNGram.check_neverHalts c5600M c5600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5600t_closed)⟩
noncomputable def c5601M : Machine 4 := unpackMachine4 21871151217
noncomputable def c5601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffd33c7cf100c303003c4cfd
noncomputable def c5601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccff0ff8ffef0f8cfef3fbffe
noncomputable def c5601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5601tl c5601tr
noncomputable def c5601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5601t⟩
theorem c5601tl_closed : every (GhostNGram.checkLocal c5601M c5601S 1) c5601tl.values = true := by
  decide +kernel
theorem c5601tr_closed : every (GhostNGram.checkLocal c5601M c5601S 1) c5601tr.values = true := by
  decide +kernel
theorem c5601t_closed : every (GhostNGram.checkLocal c5601M c5601S 1) c5601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5601tl c5601tr (by decide +kernel) c5601tl_closed c5601tr_closed
noncomputable def c5601 : VerifiedNonhalting4 := ⟨c5601M,
  GhostNGram.check_neverHalts c5601M c5601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5601t_closed)⟩
noncomputable def c5602M : Machine 4 := unpackMachine4 22511151217
noncomputable def c5602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff0f8cfef0cfcfd0ff40f100c3c3033f43f2
noncomputable def c5602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5602t⟩
theorem c5602t_closed : every (GhostNGram.checkLocal c5602M c5602S 1) c5602t.values = true := by
  decide +kernel
noncomputable def c5602 : VerifiedNonhalting4 := ⟨c5602M,
  GhostNGram.check_neverHalts c5602M c5602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5602t_closed)⟩
noncomputable def c5603M : Machine 4 := unpackMachine4 21826399437
noncomputable def c5603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c5603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3c333fc3ff3ff7ffd33f7cfd0ff43f2
noncomputable def c5603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5603tl c5603tr
noncomputable def c5603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5603t⟩
theorem c5603tl_closed : every (GhostNGram.checkLocal c5603M c5603S 1) c5603tl.values = true := by
  decide +kernel
theorem c5603tr_closed : every (GhostNGram.checkLocal c5603M c5603S 1) c5603tr.values = true := by
  decide +kernel
theorem c5603t_closed : every (GhostNGram.checkLocal c5603M c5603S 1) c5603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5603tl c5603tr (by decide +kernel) c5603tl_closed c5603tr_closed
noncomputable def c5603 : VerifiedNonhalting4 := ⟨c5603M,
  GhostNGram.check_neverHalts c5603M c5603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5603t_closed)⟩
noncomputable def c5604M : Machine 4 := unpackMachine4 21826399457
noncomputable def c5604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0f0cffd0fc80ff33f43f130f43fc00c00fc03c43fd
noncomputable def c5604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5604t⟩
theorem c5604t_closed : every (GhostNGram.checkLocal c5604M c5604S 1) c5604t.values = true := by
  decide +kernel
noncomputable def c5604 : VerifiedNonhalting4 := ⟨c5604M,
  GhostNGram.check_neverHalts c5604M c5604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5604t_closed)⟩
noncomputable def c5605M : Machine 4 := unpackMachine4 21826399497
noncomputable def c5605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f20f0cc3f03c40fd00c00fc0ff03fd
noncomputable def c5605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5605t⟩
theorem c5605t_closed : every (GhostNGram.checkLocal c5605M c5605S 1) c5605t.values = true := by
  decide +kernel
noncomputable def c5605 : VerifiedNonhalting4 := ⟨c5605M,
  GhostNGram.check_neverHalts c5605M c5605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5605t_closed)⟩
noncomputable def c5606M : Machine 4 := unpackMachine4 22466399237
noncomputable def c5606tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ff7c3fd00ff400f1c03c703fd3cf3033ccccf30c0cc000c3000cf0333f3cc
noncomputable def c5606tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3fcfff30ffcf3ff3fffcf0ff333fcfc3f2c0fc8c3f203fcfcff3
noncomputable def c5606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c5606tl c5606tr
noncomputable def c5606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c5606t⟩
theorem c5606tl_closed : every (GhostNGram.checkLocal c5606M c5606S 2) c5606tl.values = true := by
  decide +kernel
theorem c5606tr_closed : every (GhostNGram.checkLocal c5606M c5606S 2) c5606tr.values = true := by
  decide +kernel
theorem c5606t_closed : every (GhostNGram.checkLocal c5606M c5606S 2) c5606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c5606tl c5606tr (by decide +kernel) c5606tl_closed c5606tr_closed
noncomputable def c5606 : VerifiedNonhalting4 := ⟨c5606M,
  GhostNGram.check_neverHalts c5606M c5606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5606t_closed)⟩
noncomputable def c5607M : Machine 4 := unpackMachine4 22466399257
noncomputable def c5607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdc3f43f1c0f4cfdc0c4fccff30ccc00c3c0cf3300f1
noncomputable def c5607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffff3f0fc3ff0fcccf3f3cfcf2fff4cf20fc8ff3
noncomputable def c5607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5607tl c5607tr
noncomputable def c5607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5607t⟩
theorem c5607tl_closed : every (GhostNGram.checkLocal c5607M c5607S 1) c5607tl.values = true := by
  decide +kernel
theorem c5607tr_closed : every (GhostNGram.checkLocal c5607M c5607S 1) c5607tr.values = true := by
  decide +kernel
theorem c5607t_closed : every (GhostNGram.checkLocal c5607M c5607S 1) c5607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5607tl c5607tr (by decide +kernel) c5607tl_closed c5607tr_closed
noncomputable def c5607 : VerifiedNonhalting4 := ⟨c5607M,
  GhostNGram.check_neverHalts c5607M c5607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5607t_closed)⟩
noncomputable def c5608M : Machine 4 := unpackMachine4 22466399437
noncomputable def c5608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c5608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3ffc3f20ff4ffdfff43f3
noncomputable def c5608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5608tl c5608tr
noncomputable def c5608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5608t⟩
theorem c5608tl_closed : every (GhostNGram.checkLocal c5608M c5608S 1) c5608tl.values = true := by
  decide +kernel
theorem c5608tr_closed : every (GhostNGram.checkLocal c5608M c5608S 1) c5608tr.values = true := by
  decide +kernel
theorem c5608t_closed : every (GhostNGram.checkLocal c5608M c5608S 1) c5608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5608tl c5608tr (by decide +kernel) c5608tl_closed c5608tr_closed
noncomputable def c5608 : VerifiedNonhalting4 := ⟨c5608M,
  GhostNGram.check_neverHalts c5608M c5608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5608t_closed)⟩
noncomputable def c5609M : Machine 4 := unpackMachine4 22466399457
noncomputable def c5609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffff43f20fcfc3df3f4ffc00c0cfc03c43fd
noncomputable def c5609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5609t⟩
theorem c5609t_closed : every (GhostNGram.checkLocal c5609M c5609S 1) c5609t.values = true := by
  decide +kernel
noncomputable def c5609 : VerifiedNonhalting4 := ⟨c5609M,
  GhostNGram.check_neverHalts c5609M c5609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5609t_closed)⟩
noncomputable def c5610M : Machine 4 := unpackMachine4 22466399497
noncomputable def c5610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fcffd33f43fd03c403033f0ffc0fc43f2
noncomputable def c5610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5610t⟩
theorem c5610t_closed : every (GhostNGram.checkLocal c5610M c5610S 1) c5610t.values = true := by
  decide +kernel
noncomputable def c5610 : VerifiedNonhalting4 := ⟨c5610M,
  GhostNGram.check_neverHalts c5610M c5610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5610t_closed)⟩
noncomputable def c5611M : Machine 4 := unpackMachine4 23045447277
noncomputable def c5611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff00383ce03c403003303f2
noncomputable def c5611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5611t⟩
theorem c5611t_closed : every (GhostNGram.checkLocal c5611M c5611S 1) c5611t.values = true := by
  decide +kernel
noncomputable def c5611 : VerifiedNonhalting4 := ⟨c5611M,
  GhostNGram.check_neverHalts c5611M c5611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5611t_closed)⟩
noncomputable def c5612M : Machine 4 := unpackMachine4 23173447297
noncomputable def c5612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc00303383ce00fc0f103c80cc00c000c00c43f2
noncomputable def c5612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5612t⟩
theorem c5612t_closed : every (GhostNGram.checkLocal c5612M c5612S 1) c5612t.values = true := by
  decide +kernel
noncomputable def c5612 : VerifiedNonhalting4 := ⟨c5612M,
  GhostNGram.check_neverHalts c5612M c5612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5612t_closed)⟩
noncomputable def c5613M : Machine 4 := unpackMachine4 23813447297
noncomputable def c5613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc03303383ce00fc0f103c80cc00c000c30c43f2
noncomputable def c5613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5613t⟩
theorem c5613t_closed : every (GhostNGram.checkLocal c5613M c5613S 1) c5613t.values = true := by
  decide +kernel
noncomputable def c5613 : VerifiedNonhalting4 := ⟨c5613M,
  GhostNGram.check_neverHalts c5613M c5613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5613t_closed)⟩
noncomputable def c5614M : Machine 4 := unpackMachine4 23749447377
noncomputable def c5614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccff0fc8c0e0f380f133c7c0c00c30300330332
noncomputable def c5614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5614t⟩
theorem c5614t_closed : every (GhostNGram.checkLocal c5614M c5614S 1) c5614t.values = true := by
  decide +kernel
noncomputable def c5614 : VerifiedNonhalting4 := ⟨c5614M,
  GhostNGram.check_neverHalts c5614M c5614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5614t_closed)⟩
noncomputable def c5615M : Machine 4 := unpackMachine4 23045511437
noncomputable def c5615tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0c3cf0f00fcc3c03f000c3c3003c33f0
noncomputable def c5615tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ffcf3f03fccff3ffc
noncomputable def c5615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c5615tll c5615tlr
noncomputable def c5615trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330e3fcbff20c383f2ffc4ccdf3373f2
noncomputable def c5615trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcfcefc383cecf3bfce
noncomputable def c5615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c5615trl c5615trr
noncomputable def c5615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c5615tl c5615tr
noncomputable def c5615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5615t⟩
theorem c5615tll_closed : every (GhostNGram.checkLocal c5615M c5615S 1) c5615tll.values = true := by
  decide +kernel
theorem c5615tlr_closed : every (GhostNGram.checkLocal c5615M c5615S 1) c5615tlr.values = true := by
  decide +kernel
theorem c5615tl_closed : every (GhostNGram.checkLocal c5615M c5615S 1) c5615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c5615tll c5615tlr (by decide +kernel) c5615tll_closed c5615tlr_closed
theorem c5615trl_closed : every (GhostNGram.checkLocal c5615M c5615S 1) c5615trl.values = true := by
  decide +kernel
theorem c5615trr_closed : every (GhostNGram.checkLocal c5615M c5615S 1) c5615trr.values = true := by
  decide +kernel
theorem c5615tr_closed : every (GhostNGram.checkLocal c5615M c5615S 1) c5615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c5615trl c5615trr (by decide +kernel) c5615trl_closed c5615trr_closed
theorem c5615t_closed : every (GhostNGram.checkLocal c5615M c5615S 1) c5615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c5615tl c5615tr (by decide +kernel) c5615tl_closed c5615tr_closed
noncomputable def c5615 : VerifiedNonhalting4 := ⟨c5615M,
  GhostNGram.check_neverHalts c5615M c5615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5615t_closed)⟩
noncomputable def c5616M : Machine 4 := unpackMachine4 23045599437
noncomputable def c5616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03c70f13ff03fccff3ffc33f00fcc3f0c3c00c3c30f0f3cfc
noncomputable def c5616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff3f383cecf38ff20fcb3f2ffcbfce
noncomputable def c5616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5616tl c5616tr
noncomputable def c5616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5616t⟩
theorem c5616tl_closed : every (GhostNGram.checkLocal c5616M c5616S 1) c5616tl.values = true := by
  decide +kernel
theorem c5616tr_closed : every (GhostNGram.checkLocal c5616M c5616S 1) c5616tr.values = true := by
  decide +kernel
theorem c5616t_closed : every (GhostNGram.checkLocal c5616M c5616S 1) c5616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5616tl c5616tr (by decide +kernel) c5616tl_closed c5616tr_closed
noncomputable def c5616 : VerifiedNonhalting4 := ⟨c5616M,
  GhostNGram.check_neverHalts c5616M c5616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5616t_closed)⟩
noncomputable def c5617M : Machine 4 := unpackMachine4 23045447477
noncomputable def c5617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8c0e0f380f100c303003f0cf1
noncomputable def c5617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5617t⟩
theorem c5617t_closed : every (GhostNGram.checkLocal c5617M c5617S 1) c5617t.values = true := by
  decide +kernel
noncomputable def c5617 : VerifiedNonhalting4 := ⟨c5617M,
  GhostNGram.check_neverHalts c5617M c5617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5617t_closed)⟩
noncomputable def c5618M : Machine 4 := unpackMachine4 23173447497
noncomputable def c5618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80f1c3c4cf203f30fc00c003cc0f3031
noncomputable def c5618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc0330ffc3f0f3b3ce033b0ce3338fce
noncomputable def c5618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5618tl c5618tr
noncomputable def c5618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5618t⟩
theorem c5618tl_closed : every (GhostNGram.checkLocal c5618M c5618S 1) c5618tl.values = true := by
  decide +kernel
theorem c5618tr_closed : every (GhostNGram.checkLocal c5618M c5618S 1) c5618tr.values = true := by
  decide +kernel
theorem c5618t_closed : every (GhostNGram.checkLocal c5618M c5618S 1) c5618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5618tl c5618tr (by decide +kernel) c5618tl_closed c5618tr_closed
noncomputable def c5618 : VerifiedNonhalting4 := ⟨c5618M,
  GhostNGram.check_neverHalts c5618M c5618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5618t_closed)⟩
noncomputable def c5619M : Machine 4 := unpackMachine4 23813447497
noncomputable def c5619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f1c3c43f203f30fc00c003cc0f3c31
noncomputable def c5619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3330fccff0f3b3ce033b0ce3338fce
noncomputable def c5619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5619tl c5619tr
noncomputable def c5619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5619t⟩
theorem c5619tl_closed : every (GhostNGram.checkLocal c5619M c5619S 1) c5619tl.values = true := by
  decide +kernel
theorem c5619tr_closed : every (GhostNGram.checkLocal c5619M c5619S 1) c5619tr.values = true := by
  decide +kernel
theorem c5619t_closed : every (GhostNGram.checkLocal c5619M c5619S 1) c5619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5619tl c5619tr (by decide +kernel) c5619tl_closed c5619tr_closed
noncomputable def c5619 : VerifiedNonhalting4 := ⟨c5619M,
  GhostNGram.check_neverHalts c5619M c5619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5619t_closed)⟩
noncomputable def c5620M : Machine 4 := unpackMachine4 23112671217
noncomputable def c5620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc0330fc0ce0fc800e0f3803200340cd03c4030c0c003133c40f2
noncomputable def c5620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5620t⟩
theorem c5620t_closed : every (GhostNGram.checkLocal c5620M c5620S 1) c5620t.values = true := by
  decide +kernel
noncomputable def c5620 : VerifiedNonhalting4 := ⟨c5620M,
  GhostNGram.check_neverHalts c5620M c5620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5620t_closed)⟩
noncomputable def c5621M : Machine 4 := unpackMachine4 23752671217
noncomputable def c5621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f20fc8032c334ccd03cb0f1003403100c3c3003c40cd
noncomputable def c5621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3f38c3330ff0ce0f3b00e3fc800e033b3ce
noncomputable def c5621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5621tl c5621tr
noncomputable def c5621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5621t⟩
theorem c5621tl_closed : every (GhostNGram.checkLocal c5621M c5621S 1) c5621tl.values = true := by
  decide +kernel
theorem c5621tr_closed : every (GhostNGram.checkLocal c5621M c5621S 1) c5621tr.values = true := by
  decide +kernel
theorem c5621t_closed : every (GhostNGram.checkLocal c5621M c5621S 1) c5621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5621tl c5621tr (by decide +kernel) c5621tl_closed c5621tr_closed
noncomputable def c5621 : VerifiedNonhalting4 := ⟨c5621M,
  GhostNGram.check_neverHalts c5621M c5621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5621t_closed)⟩
noncomputable def c5622M : Machine 4 := unpackMachine4 23112679217
noncomputable def c5622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff0f3800300fc0f20fc800d00c00f103340ce
noncomputable def c5622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5622t⟩
theorem c5622t_closed : every (GhostNGram.checkLocal c5622M c5622S 1) c5622t.values = true := by
  decide +kernel
noncomputable def c5622 : VerifiedNonhalting4 := ⟨c5622M,
  GhostNGram.check_neverHalts c5622M c5622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5622t_closed)⟩
noncomputable def c5623M : Machine 4 := unpackMachine4 23752679217
noncomputable def c5623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc03303383ce00fc0cd03c80f100c0c3000343f2
noncomputable def c5623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5623t⟩
theorem c5623t_closed : every (GhostNGram.checkLocal c5623M c5623S 1) c5623t.values = true := by
  decide +kernel
noncomputable def c5623 : VerifiedNonhalting4 := ⟨c5623M,
  GhostNGram.check_neverHalts c5623M c5623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5623t_closed)⟩
noncomputable def c5624M : Machine 4 := unpackMachine4 23112751217
noncomputable def c5624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f230c80fdc3f4cf2f3c70f133c703100c303003c703d
noncomputable def c5624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc033f3bfcef0ffcce0f38c0e3fcbff2333b3ce
noncomputable def c5624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5624tl c5624tr
noncomputable def c5624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5624t⟩
theorem c5624tl_closed : every (GhostNGram.checkLocal c5624M c5624S 1) c5624tl.values = true := by
  decide +kernel
theorem c5624tr_closed : every (GhostNGram.checkLocal c5624M c5624S 1) c5624tr.values = true := by
  decide +kernel
theorem c5624t_closed : every (GhostNGram.checkLocal c5624M c5624S 1) c5624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5624tl c5624tr (by decide +kernel) c5624tl_closed c5624tr_closed
noncomputable def c5624 : VerifiedNonhalting4 := ⟨c5624M,
  GhostNGram.check_neverHalts c5624M c5624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5624t_closed)⟩
noncomputable def c5625M : Machine 4 := unpackMachine4 23752751217
noncomputable def c5625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f230c8cfdf3f4cf203f70f1c0f703100c3c3003c70fd
noncomputable def c5625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ccfceff3bc3f0f38ccef338c0e3fcbff2f03b3ce
noncomputable def c5625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5625tl c5625tr
noncomputable def c5625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5625t⟩
theorem c5625tl_closed : every (GhostNGram.checkLocal c5625M c5625S 1) c5625tl.values = true := by
  decide +kernel
theorem c5625tr_closed : every (GhostNGram.checkLocal c5625M c5625S 1) c5625tr.values = true := by
  decide +kernel
theorem c5625t_closed : every (GhostNGram.checkLocal c5625M c5625S 1) c5625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5625tl c5625tr (by decide +kernel) c5625tl_closed c5625tr_closed
noncomputable def c5625 : VerifiedNonhalting4 := ⟨c5625M,
  GhostNGram.check_neverHalts c5625M c5625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5625t_closed)⟩
noncomputable def c5626M : Machine 4 := unpackMachine4 23112759217
noncomputable def c5626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03383ce300c03d03f40f100c303033c43f2
noncomputable def c5626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5626t⟩
theorem c5626t_closed : every (GhostNGram.checkLocal c5626M c5626S 1) c5626t.values = true := by
  decide +kernel
noncomputable def c5626 : VerifiedNonhalting4 := ⟨c5626M,
  GhostNGram.check_neverHalts c5626M c5626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5626t_closed)⟩
noncomputable def c5627M : Machine 4 := unpackMachine4 23752759217
noncomputable def c5627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80fdc3f4cfdc3c403d00c3c3003c703d
noncomputable def c5627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3330ffc3f0f3b3ce033b0ce3338fce
noncomputable def c5627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5627tl c5627tr
noncomputable def c5627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5627t⟩
theorem c5627tl_closed : every (GhostNGram.checkLocal c5627M c5627S 1) c5627tl.values = true := by
  decide +kernel
theorem c5627tr_closed : every (GhostNGram.checkLocal c5627M c5627S 1) c5627tr.values = true := by
  decide +kernel
theorem c5627t_closed : every (GhostNGram.checkLocal c5627M c5627S 1) c5627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5627tl c5627tr (by decide +kernel) c5627tl_closed c5627tr_closed
noncomputable def c5627 : VerifiedNonhalting4 := ⟨c5627M,
  GhostNGram.check_neverHalts c5627M c5627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5627t_closed)⟩
noncomputable def c5628M : Machine 4 := unpackMachine4 23115847217
noncomputable def c5628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0333fc00e03383ce33c403200c303003c43f2
noncomputable def c5628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5628t⟩
theorem c5628t_closed : every (GhostNGram.checkLocal c5628M c5628S 1) c5628t.values = true := by
  decide +kernel
noncomputable def c5628 : VerifiedNonhalting4 := ⟨c5628M,
  GhostNGram.check_neverHalts c5628M c5628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5628t_closed)⟩
noncomputable def c5629M : Machine 4 := unpackMachine4 23179847217
noncomputable def c5629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x383f2cfc8ff2c3c403200c303103c4cf2
noncomputable def c5629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc03f0fccff0f3b3ce033b0ce3338fce
noncomputable def c5629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c5629tl c5629tr
noncomputable def c5629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5629t⟩
theorem c5629tl_closed : every (GhostNGram.checkLocal c5629M c5629S 1) c5629tl.values = true := by
  decide +kernel
theorem c5629tr_closed : every (GhostNGram.checkLocal c5629M c5629S 1) c5629tr.values = true := by
  decide +kernel
theorem c5629t_closed : every (GhostNGram.checkLocal c5629M c5629S 1) c5629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c5629tl c5629tr (by decide +kernel) c5629tl_closed c5629tr_closed
noncomputable def c5629 : VerifiedNonhalting4 := ⟨c5629M,
  GhostNGram.check_neverHalts c5629M c5629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5629t_closed)⟩
noncomputable def c5630M : Machine 4 := unpackMachine4 23755863217
noncomputable def c5630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8ccd00c80f203c70f100c3c3000c700d
noncomputable def c5630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcfce30ccc3fc3383ce3fc800e033b3ce
noncomputable def c5630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5630tl c5630tr
noncomputable def c5630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5630t⟩
theorem c5630tl_closed : every (GhostNGram.checkLocal c5630M c5630S 1) c5630tl.values = true := by
  decide +kernel
theorem c5630tr_closed : every (GhostNGram.checkLocal c5630M c5630S 1) c5630tr.values = true := by
  decide +kernel
theorem c5630t_closed : every (GhostNGram.checkLocal c5630M c5630S 1) c5630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5630tl c5630tr (by decide +kernel) c5630tl_closed c5630tr_closed
noncomputable def c5630 : VerifiedNonhalting4 := ⟨c5630M,
  GhostNGram.check_neverHalts c5630M c5630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5630t_closed)⟩
noncomputable def c5631M : Machine 4 := unpackMachine4 23755871217
noncomputable def c5631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff200c83f2cfcb0f100c3c3003c4ccd
noncomputable def c5631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f38c3333fc3cec0380cec33b3ce
noncomputable def c5631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c5631tl c5631tr
noncomputable def c5631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5631t⟩
theorem c5631tl_closed : every (GhostNGram.checkLocal c5631M c5631S 1) c5631tl.values = true := by
  decide +kernel
theorem c5631tr_closed : every (GhostNGram.checkLocal c5631M c5631S 1) c5631tr.values = true := by
  decide +kernel
theorem c5631t_closed : every (GhostNGram.checkLocal c5631M c5631S 1) c5631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c5631tl c5631tr (by decide +kernel) c5631tl_closed c5631tr_closed
noncomputable def c5631 : VerifiedNonhalting4 := ⟨c5631M,
  GhostNGram.check_neverHalts c5631M c5631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5631t_closed)⟩
noncomputable def c5632M : Machine 4 := unpackMachine4 23755879217
noncomputable def c5632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff20038cf20fcb3f2c3c4ccd00c3c3003c4032
noncomputable def c5632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc33c0ffc3f0f3b3ce033b0ce3338fce
noncomputable def c5632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c5632tl c5632tr
noncomputable def c5632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5632t⟩
theorem c5632tl_closed : every (GhostNGram.checkLocal c5632M c5632S 1) c5632tl.values = true := by
  decide +kernel
theorem c5632tr_closed : every (GhostNGram.checkLocal c5632M c5632S 1) c5632tr.values = true := by
  decide +kernel
theorem c5632t_closed : every (GhostNGram.checkLocal c5632M c5632S 1) c5632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c5632tl c5632tr (by decide +kernel) c5632tl_closed c5632tr_closed
noncomputable def c5632 : VerifiedNonhalting4 := ⟨c5632M,
  GhostNGram.check_neverHalts c5632M c5632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5632t_closed)⟩
noncomputable def c5633M : Machine 4 := unpackMachine4 23755911217
noncomputable def c5633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fccff0f3830e0338c330fc803203c80f100c3c30333400e
noncomputable def c5633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5633t⟩
theorem c5633t_closed : every (GhostNGram.checkLocal c5633M c5633S 1) c5633t.values = true := by
  decide +kernel
noncomputable def c5633 : VerifiedNonhalting4 := ⟨c5633M,
  GhostNGram.check_neverHalts c5633M c5633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5633t_closed)⟩
noncomputable def c5634M : Machine 4 := unpackMachine4 23755919217
noncomputable def c5634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xe003c80cf200fc830cd000c0f030003c40032
noncomputable def c5634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc033f0ccfc3033003380cce00f38303f
noncomputable def c5634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c5634tl c5634tr
noncomputable def c5634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c5634t⟩
theorem c5634tl_closed : every (GhostNGram.checkLocal c5634M c5634S 2) c5634tl.values = true := by
  decide +kernel
theorem c5634tr_closed : every (GhostNGram.checkLocal c5634M c5634S 2) c5634tr.values = true := by
  decide +kernel
theorem c5634t_closed : every (GhostNGram.checkLocal c5634M c5634S 2) c5634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c5634tl c5634tr (by decide +kernel) c5634tl_closed c5634tr_closed
noncomputable def c5634 : VerifiedNonhalting4 := ⟨c5634M,
  GhostNGram.check_neverHalts c5634M c5634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5634t_closed)⟩
noncomputable def c5635M : Machine 4 := unpackMachine4 23755943217
noncomputable def c5635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f2f3f4032cfcb0f1f0f7c3100c3c3003c4cfd
noncomputable def c5635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3f3bfce30cfcce0f3b0cec0380ce333b3ce
noncomputable def c5635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c5635tl c5635tr
noncomputable def c5635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5635t⟩
theorem c5635tl_closed : every (GhostNGram.checkLocal c5635M c5635S 1) c5635tl.values = true := by
  decide +kernel
theorem c5635tr_closed : every (GhostNGram.checkLocal c5635M c5635S 1) c5635tr.values = true := by
  decide +kernel
theorem c5635t_closed : every (GhostNGram.checkLocal c5635M c5635S 1) c5635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c5635tl c5635tr (by decide +kernel) c5635tl_closed c5635tr_closed
noncomputable def c5635 : VerifiedNonhalting4 := ⟨c5635M,
  GhostNGram.check_neverHalts c5635M c5635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5635t_closed)⟩
noncomputable def c5636M : Machine 4 := unpackMachine4 23755951217
noncomputable def c5636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8032c0c83f2c3c4cfd00c3c3003c7cfd
noncomputable def c5636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcfceff38c33c3383ce003bc0e033b3ce
noncomputable def c5636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5636tl c5636tr
noncomputable def c5636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5636t⟩
theorem c5636tl_closed : every (GhostNGram.checkLocal c5636M c5636S 1) c5636tl.values = true := by
  decide +kernel
theorem c5636tr_closed : every (GhostNGram.checkLocal c5636M c5636S 1) c5636tr.values = true := by
  decide +kernel
theorem c5636t_closed : every (GhostNGram.checkLocal c5636M c5636S 1) c5636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5636tl c5636tr (by decide +kernel) c5636tl_closed c5636tr_closed
noncomputable def c5636 : VerifiedNonhalting4 := ⟨c5636M,
  GhostNGram.check_neverHalts c5636M c5636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5636t_closed)⟩
noncomputable def c5637M : Machine 4 := unpackMachine4 23755959217
noncomputable def c5637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x383f2cfc8ff2c3c4cfd00c3c3003c4032
noncomputable def c5637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc33f0fccff0f3b3ce033b0ce3338fce
noncomputable def c5637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c5637tl c5637tr
noncomputable def c5637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5637t⟩
theorem c5637tl_closed : every (GhostNGram.checkLocal c5637M c5637S 1) c5637tl.values = true := by
  decide +kernel
theorem c5637tr_closed : every (GhostNGram.checkLocal c5637M c5637S 1) c5637tr.values = true := by
  decide +kernel
theorem c5637t_closed : every (GhostNGram.checkLocal c5637M c5637S 1) c5637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c5637tl c5637tr (by decide +kernel) c5637tl_closed c5637tr_closed
noncomputable def c5637 : VerifiedNonhalting4 := ⟨c5637M,
  GhostNGram.check_neverHalts c5637M c5637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5637t_closed)⟩
noncomputable def c5638M : Machine 4 := unpackMachine4 23755983217
noncomputable def c5638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f3800e0338c3300c8cfd0ff40f100c3c300fc43f2
noncomputable def c5638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5638t⟩
theorem c5638t_closed : every (GhostNGram.checkLocal c5638M c5638S 1) c5638t.values = true := by
  decide +kernel
noncomputable def c5638 : VerifiedNonhalting4 := ⟨c5638M,
  GhostNGram.check_neverHalts c5638M c5638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5638t_closed)⟩
noncomputable def c5639M : Machine 4 := unpackMachine4 23755991217
noncomputable def c5639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333fc00e03383ce33f403200c3c3003c43f2
noncomputable def c5639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5639t⟩
theorem c5639t_closed : every (GhostNGram.checkLocal c5639M c5639S 1) c5639t.values = true := by
  decide +kernel
noncomputable def c5639 : VerifiedNonhalting4 := ⟨c5639M,
  GhostNGram.check_neverHalts c5639M c5639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5639t_closed)⟩
noncomputable def c5640M : Machine 4 := unpackMachine4 23755999217
noncomputable def c5640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffcc3303383ce33fc0320fc80f100c3c3033f400e
noncomputable def c5640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5640t⟩
theorem c5640t_closed : every (GhostNGram.checkLocal c5640M c5640S 1) c5640t.values = true := by
  decide +kernel
noncomputable def c5640 : VerifiedNonhalting4 := ⟨c5640M,
  GhostNGram.check_neverHalts c5640M c5640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5640t_closed)⟩
noncomputable def c5641M : Machine 4 := unpackMachine4 23819847217
noncomputable def c5641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe0fcb3f23fcb0f100c3c3103c4032
noncomputable def c5641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f38c3333fc3ce033b0ce333b3ce
noncomputable def c5641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c5641tl c5641tr
noncomputable def c5641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5641t⟩
theorem c5641tl_closed : every (GhostNGram.checkLocal c5641M c5641S 1) c5641tl.values = true := by
  decide +kernel
theorem c5641tr_closed : every (GhostNGram.checkLocal c5641M c5641S 1) c5641tr.values = true := by
  decide +kernel
theorem c5641t_closed : every (GhostNGram.checkLocal c5641M c5641S 1) c5641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c5641tl c5641tr (by decide +kernel) c5641tl_closed c5641tr_closed
noncomputable def c5641 : VerifiedNonhalting4 := ⟨c5641M,
  GhostNGram.check_neverHalts c5641M c5641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5641t_closed)⟩
noncomputable def c5642M : Machine 4 := unpackMachine4 23195895217
noncomputable def c5642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700dcc34f3000c0c300cc00f1
noncomputable def c5642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcfc333fc3cecf343320fc8cc3
noncomputable def c5642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c5642tl c5642tr
noncomputable def c5642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5642t⟩
theorem c5642tl_closed : every (GhostNGram.checkLocal c5642M c5642S 1) c5642tl.values = true := by
  decide +kernel
theorem c5642tr_closed : every (GhostNGram.checkLocal c5642M c5642S 1) c5642tr.values = true := by
  decide +kernel
theorem c5642t_closed : every (GhostNGram.checkLocal c5642M c5642S 1) c5642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c5642tl c5642tr (by decide +kernel) c5642tl_closed c5642tr_closed
noncomputable def c5642 : VerifiedNonhalting4 := ⟨c5642M,
  GhostNGram.check_neverHalts c5642M c5642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5642t_closed)⟩
noncomputable def c5643M : Machine 4 := unpackMachine4 23195975217
noncomputable def c5643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f43f1c0f4ff000c0cf00fc00f1
noncomputable def c5643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcfc333fc3cecff43320fc8cc3
noncomputable def c5643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5643tl c5643tr
noncomputable def c5643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5643t⟩
theorem c5643tl_closed : every (GhostNGram.checkLocal c5643M c5643S 1) c5643tl.values = true := by
  decide +kernel
theorem c5643tr_closed : every (GhostNGram.checkLocal c5643M c5643S 1) c5643tr.values = true := by
  decide +kernel
theorem c5643t_closed : every (GhostNGram.checkLocal c5643M c5643S 1) c5643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5643tl c5643tr (by decide +kernel) c5643tl_closed c5643tr_closed
noncomputable def c5643 : VerifiedNonhalting4 := ⟨c5643M,
  GhostNGram.check_neverHalts c5643M c5643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5643t_closed)⟩
noncomputable def c5644M : Machine 4 := unpackMachine4 23771847337
noncomputable def c5644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fc3ce0cc83f233cffccfc33cccf0300300030c0c3c300f1
noncomputable def c5644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5644t⟩
theorem c5644t_closed : every (GhostNGram.checkLocal c5644M c5644S 1) c5644t.values = true := by
  decide +kernel
noncomputable def c5644 : VerifiedNonhalting4 := ⟨c5644M,
  GhostNGram.check_neverHalts c5644M c5644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5644t_closed)⟩
noncomputable def c5645M : Machine 4 := unpackMachine4 23771847397
noncomputable def c5645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fcff30f38cf330fc3f203c4332f330030f033f0cff300ce
noncomputable def c5645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5645t⟩
theorem c5645t_closed : every (GhostNGram.checkLocal c5645M c5645S 1) c5645t.values = true := by
  decide +kernel
noncomputable def c5645 : VerifiedNonhalting4 := ⟨c5645M,
  GhostNGram.check_neverHalts c5645M c5645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5645t_closed)⟩
noncomputable def c5646M : Machine 4 := unpackMachine4 23771847537
noncomputable def c5646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c03f0f0f3cfc
noncomputable def c5646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333fc3ce0fc43320fc8cf3
noncomputable def c5646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5646tl c5646tr
noncomputable def c5646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5646t⟩
theorem c5646tl_closed : every (GhostNGram.checkLocal c5646M c5646S 1) c5646tl.values = true := by
  decide +kernel
theorem c5646tr_closed : every (GhostNGram.checkLocal c5646M c5646S 1) c5646tr.values = true := by
  decide +kernel
theorem c5646t_closed : every (GhostNGram.checkLocal c5646M c5646S 1) c5646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5646tl c5646tr (by decide +kernel) c5646tl_closed c5646tr_closed
noncomputable def c5646 : VerifiedNonhalting4 := ⟨c5646M,
  GhostNGram.check_neverHalts c5646M c5646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5646t_closed)⟩
noncomputable def c5647M : Machine 4 := unpackMachine4 23771847597
noncomputable def c5647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0f38cf33fcc0f10ccbcfc00c3c3cfff03f2
noncomputable def c5647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5647t⟩
theorem c5647t_closed : every (GhostNGram.checkLocal c5647M c5647S 1) c5647t.values = true := by
  decide +kernel
noncomputable def c5647 : VerifiedNonhalting4 := ⟨c5647M,
  GhostNGram.check_neverHalts c5647M c5647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5647t_closed)⟩
noncomputable def c5648M : Machine 4 := unpackMachine4 23077471277
noncomputable def c5648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80cdc3343f2f3300f100c0c3033330f1
noncomputable def c5648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fc3feffc803ec0fb3fe
noncomputable def c5648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5648tl c5648tr
noncomputable def c5648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5648t⟩
theorem c5648tl_closed : every (GhostNGram.checkLocal c5648M c5648S 1) c5648tl.values = true := by
  decide +kernel
theorem c5648tr_closed : every (GhostNGram.checkLocal c5648M c5648S 1) c5648tr.values = true := by
  decide +kernel
theorem c5648t_closed : every (GhostNGram.checkLocal c5648M c5648S 1) c5648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5648tl c5648tr (by decide +kernel) c5648tl_closed c5648tr_closed
noncomputable def c5648 : VerifiedNonhalting4 := ⟨c5648M,
  GhostNGram.check_neverHalts c5648M c5648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5648t_closed)⟩
noncomputable def c5649M : Machine 4 := unpackMachine4 23077495277
noncomputable def c5649tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33000f1ccfc33ff00c3303f30cc3c00330000c330300ccc33cf0
noncomputable def c5649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff0f3fcc33e33cf803fe33f3403f2303340ccd30f34c03e
noncomputable def c5649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c5649tl c5649tr
noncomputable def c5649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c5649t⟩
theorem c5649tl_closed : every (GhostNGram.checkLocal c5649M c5649S 2) c5649tl.values = true := by
  decide +kernel
theorem c5649tr_closed : every (GhostNGram.checkLocal c5649M c5649S 2) c5649tr.values = true := by
  decide +kernel
theorem c5649t_closed : every (GhostNGram.checkLocal c5649M c5649S 2) c5649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c5649tl c5649tr (by decide +kernel) c5649tl_closed c5649tr_closed
noncomputable def c5649 : VerifiedNonhalting4 := ⟨c5649M,
  GhostNGram.check_neverHalts c5649M c5649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5649t_closed)⟩
noncomputable def c5650M : Machine 4 := unpackMachine4 23077551277
noncomputable def c5650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43f203f70fd33f7ccc03c7c3000c0c3033330f1
noncomputable def c5650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3fe3ffbffe30fbc3e3fcbff2c0f83fe
noncomputable def c5650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5650tl c5650tr
noncomputable def c5650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5650t⟩
theorem c5650tl_closed : every (GhostNGram.checkLocal c5650M c5650S 1) c5650tl.values = true := by
  decide +kernel
theorem c5650tr_closed : every (GhostNGram.checkLocal c5650M c5650S 1) c5650tr.values = true := by
  decide +kernel
theorem c5650t_closed : every (GhostNGram.checkLocal c5650M c5650S 1) c5650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5650tl c5650tr (by decide +kernel) c5650tl_closed c5650tr_closed
noncomputable def c5650 : VerifiedNonhalting4 := ⟨c5650M,
  GhostNGram.check_neverHalts c5650M c5650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5650t_closed)⟩
noncomputable def c5651M : Machine 4 := unpackMachine4 23077575277
noncomputable def c5651tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8d1335cd6e12e480735b88d1201cd6e12e4cd735b8000135cc6000088003a34000000006012e480001808d120000600008ae63a34
noncomputable def c5651tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa25c000e69400000032810000b98ca05c9700039a58d12b9add3000880735d04b9239add323448e6b74c4b92b9add30008cd735d0
noncomputable def c5651tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298288097100) c5651tll c5651tlr
noncomputable def c5651trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13194e080000e6b9c50000b9ae7140000065382725cb9ae6968972e6b9a5725c39ae6968970e6b9a5046839ae69411a2e6b9a5
noncomputable def c5651trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeb98da5dc974d734aea25d35cd2b80038003697000131b6279c9700734ae0468000123811a4d7348e000001b627a89700734ae
noncomputable def c5651tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1964679103630) c5651trl c5651trr
noncomputable def c5651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75698813349) c5651tl c5651tr
noncomputable def c5651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x135cc039ae6b1cd6b98c0018000), (unpackWindows 7 3 5 0x8d0008d12e725d1a252e48000), c5651t⟩
theorem c5651tll_closed : every (GhostNGram.checkLocal c5651M c5651S 2) c5651tll.values = true := by
  decide +kernel
theorem c5651tlr_closed : every (GhostNGram.checkLocal c5651M c5651S 2) c5651tlr.values = true := by
  decide +kernel
theorem c5651tl_closed : every (GhostNGram.checkLocal c5651M c5651S 2) c5651tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298288097100) c5651tll c5651tlr (by decide +kernel) c5651tll_closed c5651tlr_closed
theorem c5651trl_closed : every (GhostNGram.checkLocal c5651M c5651S 2) c5651trl.values = true := by
  decide +kernel
theorem c5651trr_closed : every (GhostNGram.checkLocal c5651M c5651S 2) c5651trr.values = true := by
  decide +kernel
theorem c5651tr_closed : every (GhostNGram.checkLocal c5651M c5651S 2) c5651tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1964679103630) c5651trl c5651trr (by decide +kernel) c5651trl_closed c5651trr_closed
theorem c5651t_closed : every (GhostNGram.checkLocal c5651M c5651S 2) c5651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75698813349) c5651tl c5651tr (by decide +kernel) c5651tl_closed c5651tr_closed
noncomputable def c5651 : VerifiedNonhalting4 := ⟨c5651M,
  GhostNGram.check_neverHalts c5651M c5651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5651t_closed)⟩
noncomputable def c5652M : Machine 4 := unpackMachine4 23077591277
noncomputable def c5652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c40fdc3f7ccc00c0c3033300f1
noncomputable def c5652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fc3fe3fcbff2c0fb3fe
noncomputable def c5652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5652tl c5652tr
noncomputable def c5652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5652t⟩
theorem c5652tl_closed : every (GhostNGram.checkLocal c5652M c5652S 1) c5652tl.values = true := by
  decide +kernel
theorem c5652tr_closed : every (GhostNGram.checkLocal c5652M c5652S 1) c5652tr.values = true := by
  decide +kernel
theorem c5652t_closed : every (GhostNGram.checkLocal c5652M c5652S 1) c5652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5652tl c5652tr (by decide +kernel) c5652tl_closed c5652tr_closed
noncomputable def c5652 : VerifiedNonhalting4 := ⟨c5652M,
  GhostNGram.check_neverHalts c5652M c5652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5652t_closed)⟩
noncomputable def c5653M : Machine 4 := unpackMachine4 23205447297
noncomputable def c5653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f233c80f2c3cbcf203c7ccc00c7c0c00c0c0c33330f1
noncomputable def c5653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ff003c0ffc3f3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c5653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5653tl c5653tr
noncomputable def c5653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5653t⟩
theorem c5653tl_closed : every (GhostNGram.checkLocal c5653M c5653S 1) c5653tl.values = true := by
  decide +kernel
theorem c5653tr_closed : every (GhostNGram.checkLocal c5653M c5653S 1) c5653tr.values = true := by
  decide +kernel
theorem c5653t_closed : every (GhostNGram.checkLocal c5653M c5653S 1) c5653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5653tl c5653tr (by decide +kernel) c5653tl_closed c5653tr_closed
noncomputable def c5653 : VerifiedNonhalting4 := ⟨c5653M,
  GhostNGram.check_neverHalts c5653M c5653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5653t_closed)⟩
noncomputable def c5654M : Machine 4 := unpackMachine4 23269447297
noncomputable def c5654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcbcf2c0c8cf20fc80f1c3c4ccc00c3c0cf330032
noncomputable def c5654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff300f03ff0fcffefff83fe33fbcfecffb003
noncomputable def c5654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5654tl c5654tr
noncomputable def c5654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5654t⟩
theorem c5654tl_closed : every (GhostNGram.checkLocal c5654M c5654S 1) c5654tl.values = true := by
  decide +kernel
theorem c5654tr_closed : every (GhostNGram.checkLocal c5654M c5654S 1) c5654tr.values = true := by
  decide +kernel
theorem c5654t_closed : every (GhostNGram.checkLocal c5654M c5654S 1) c5654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5654tl c5654tr (by decide +kernel) c5654tl_closed c5654tr_closed
noncomputable def c5654 : VerifiedNonhalting4 := ⟨c5654M,
  GhostNGram.check_neverHalts c5654M c5654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5654t_closed)⟩
noncomputable def c5655M : Machine 4 := unpackMachine4 23845447297
noncomputable def c5655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcbcf2c3c4cf20fcbccc30c7c0c00c0c0c33300f1
noncomputable def c5655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ff03ffffb033f0fc3fecff8cfe03fb0fef3f8ffe
noncomputable def c5655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5655tl c5655tr
noncomputable def c5655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5655t⟩
theorem c5655tl_closed : every (GhostNGram.checkLocal c5655M c5655S 1) c5655tl.values = true := by
  decide +kernel
theorem c5655tr_closed : every (GhostNGram.checkLocal c5655M c5655S 1) c5655tr.values = true := by
  decide +kernel
theorem c5655t_closed : every (GhostNGram.checkLocal c5655M c5655S 1) c5655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5655tl c5655tr (by decide +kernel) c5655tl_closed c5655tr_closed
noncomputable def c5655 : VerifiedNonhalting4 := ⟨c5655M,
  GhostNGram.check_neverHalts c5655M c5655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5655t_closed)⟩
noncomputable def c5656M : Machine 4 := unpackMachine4 23909447297
noncomputable def c5656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcbcf2f0c8cf20fc80f1c3c4ccc00c3c0cf330c32
noncomputable def c5656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0cf03ff0fcffefff83fe33fbcfecffb033
noncomputable def c5656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5656tl c5656tr
noncomputable def c5656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5656t⟩
theorem c5656tl_closed : every (GhostNGram.checkLocal c5656M c5656S 1) c5656tl.values = true := by
  decide +kernel
theorem c5656tr_closed : every (GhostNGram.checkLocal c5656M c5656S 1) c5656tr.values = true := by
  decide +kernel
theorem c5656t_closed : every (GhostNGram.checkLocal c5656M c5656S 1) c5656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5656tl c5656tr (by decide +kernel) c5656tl_closed c5656tr_closed
noncomputable def c5656 : VerifiedNonhalting4 := ⟨c5656M,
  GhostNGram.check_neverHalts c5656M c5656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5656t_closed)⟩
noncomputable def c5657M : Machine 4 := unpackMachine4 23077519437
noncomputable def c5657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdfff00f1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c5657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfcc3f0cfff3ff3f80fe33f80f23f37fcd0fc83fe
noncomputable def c5657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5657tl c5657tr
noncomputable def c5657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5657t⟩
theorem c5657tl_closed : every (GhostNGram.checkLocal c5657M c5657S 1) c5657tl.values = true := by
  decide +kernel
theorem c5657tr_closed : every (GhostNGram.checkLocal c5657M c5657S 1) c5657tr.values = true := by
  decide +kernel
theorem c5657t_closed : every (GhostNGram.checkLocal c5657M c5657S 1) c5657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5657tl c5657tr (by decide +kernel) c5657tl_closed c5657tr_closed
noncomputable def c5657 : VerifiedNonhalting4 := ⟨c5657M,
  GhostNGram.check_neverHalts c5657M c5657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5657t_closed)⟩
noncomputable def c5658M : Machine 4 := unpackMachine4 23077599437
noncomputable def c5658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c5658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffffe0fc83fe3ff8cff
noncomputable def c5658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5658tl c5658tr
noncomputable def c5658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5658t⟩
theorem c5658tl_closed : every (GhostNGram.checkLocal c5658M c5658S 1) c5658tl.values = true := by
  decide +kernel
theorem c5658tr_closed : every (GhostNGram.checkLocal c5658M c5658S 1) c5658tr.values = true := by
  decide +kernel
theorem c5658t_closed : every (GhostNGram.checkLocal c5658M c5658S 1) c5658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5658tl c5658tr (by decide +kernel) c5658tl_closed c5658tr_closed
noncomputable def c5658 : VerifiedNonhalting4 := ⟨c5658M,
  GhostNGram.check_neverHalts c5658M c5658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5658t_closed)⟩
noncomputable def c5659M : Machine 4 := unpackMachine4 23077471477
noncomputable def c5659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343f203370cd3337cfc03c7c3000c0c3033f30f1
noncomputable def c5659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3fe3ffbffec0fbc3e3fcbff200f83fe
noncomputable def c5659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5659tl c5659tr
noncomputable def c5659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5659t⟩
theorem c5659tl_closed : every (GhostNGram.checkLocal c5659M c5659S 1) c5659tl.values = true := by
  decide +kernel
theorem c5659tr_closed : every (GhostNGram.checkLocal c5659M c5659S 1) c5659tr.values = true := by
  decide +kernel
theorem c5659t_closed : every (GhostNGram.checkLocal c5659M c5659S 1) c5659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5659tl c5659tr (by decide +kernel) c5659tl_closed c5659tr_closed
noncomputable def c5659 : VerifiedNonhalting4 := ⟨c5659M,
  GhostNGram.check_neverHalts c5659M c5659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5659t_closed)⟩
noncomputable def c5660M : Machine 4 := unpackMachine4 23077551477
noncomputable def c5660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f2f0f83fe03c4cfd00c3c3033f3cfd
noncomputable def c5660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5660t⟩
theorem c5660t_closed : every (GhostNGram.checkLocal c5660M c5660S 1) c5660t.values = true := by
  decide +kernel
noncomputable def c5660 : VerifiedNonhalting4 := ⟨c5660M,
  GhostNGram.check_neverHalts c5660M c5660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5660t_closed)⟩
noncomputable def c5661M : Machine 4 := unpackMachine4 23077591477
noncomputable def c5661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe33fc3fe0fcbc3e3ff80f133f4cfc00c3c30f3f3cfd
noncomputable def c5661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5661t⟩
theorem c5661t_closed : every (GhostNGram.checkLocal c5661M c5661S 1) c5661t.values = true := by
  decide +kernel
noncomputable def c5661 : VerifiedNonhalting4 := ⟨c5661M,
  GhostNGram.check_neverHalts c5661M c5661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5661t_closed)⟩
noncomputable def c5662M : Machine 4 := unpackMachine4 23205447497
noncomputable def c5662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff0ff8cfef3fbc03f3c80f133c8cfc00c3c3cc0c43f2
noncomputable def c5662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5662t⟩
theorem c5662t_closed : every (GhostNGram.checkLocal c5662M c5662S 1) c5662t.values = true := by
  decide +kernel
noncomputable def c5662 : VerifiedNonhalting4 := ⟨c5662M,
  GhostNGram.check_neverHalts c5662M c5662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5662t_closed)⟩
noncomputable def c5663M : Machine 4 := unpackMachine4 23269447497
noncomputable def c5663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcb0320fcb3f2f3f00f100c3c3c33f30f1
noncomputable def c5663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccff3ffbffef3f83fecff8c03
noncomputable def c5663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5663tl c5663tr
noncomputable def c5663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5663t⟩
theorem c5663tl_closed : every (GhostNGram.checkLocal c5663M c5663S 1) c5663tl.values = true := by
  decide +kernel
theorem c5663tr_closed : every (GhostNGram.checkLocal c5663M c5663S 1) c5663tr.values = true := by
  decide +kernel
theorem c5663t_closed : every (GhostNGram.checkLocal c5663M c5663S 1) c5663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5663tl c5663tr (by decide +kernel) c5663tl_closed c5663tr_closed
noncomputable def c5663 : VerifiedNonhalting4 := ⟨c5663M,
  GhostNGram.check_neverHalts c5663M c5663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5663t_closed)⟩
noncomputable def c5664M : Machine 4 := unpackMachine4 23845447497
noncomputable def c5664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff3f83fef0cc0f10fc8cfc00c3c3cf0c4cfe
noncomputable def c5664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5664t⟩
theorem c5664t_closed : every (GhostNGram.checkLocal c5664M c5664S 1) c5664t.values = true := by
  decide +kernel
noncomputable def c5664 : VerifiedNonhalting4 := ⟨c5664M,
  GhostNGram.check_neverHalts c5664M c5664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5664t_closed)⟩
noncomputable def c5665M : Machine 4 := unpackMachine4 23909447497
noncomputable def c5665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff3f83fef0cfc320fc8cfc00c3c3c03c4cfe
noncomputable def c5665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5665t⟩
theorem c5665t_closed : every (GhostNGram.checkLocal c5665M c5665S 1) c5665t.values = true := by
  decide +kernel
noncomputable def c5665 : VerifiedNonhalting4 := ⟨c5665M,
  GhostNGram.check_neverHalts c5665M c5665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5665t_closed)⟩
noncomputable def c5666M : Machine 4 := unpackMachine4 23144671217
noncomputable def c5666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83f23034ccdf3370f133c4c3100c303003c7cf1
noncomputable def c5666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffe300f0fe0ffb03e3fcbff203fb3fe
noncomputable def c5666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5666tl c5666tr
noncomputable def c5666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5666t⟩
theorem c5666tl_closed : every (GhostNGram.checkLocal c5666M c5666S 1) c5666tl.values = true := by
  decide +kernel
theorem c5666tr_closed : every (GhostNGram.checkLocal c5666M c5666S 1) c5666tr.values = true := by
  decide +kernel
theorem c5666t_closed : every (GhostNGram.checkLocal c5666M c5666S 1) c5666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5666tl c5666tr (by decide +kernel) c5666tl_closed c5666tr_closed
noncomputable def c5666 : VerifiedNonhalting4 := ⟨c5666M,
  GhostNGram.check_neverHalts c5666M c5666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5666t_closed)⟩
noncomputable def c5667M : Machine 4 := unpackMachine4 23784671217
noncomputable def c5667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8ccdf33703203c70f100c3c3030c4c0d
noncomputable def c5667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff8c33c3f83feffcb03e03fb3fe
noncomputable def c5667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5667tl c5667tr
noncomputable def c5667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5667t⟩
theorem c5667tl_closed : every (GhostNGram.checkLocal c5667M c5667S 1) c5667tl.values = true := by
  decide +kernel
theorem c5667tr_closed : every (GhostNGram.checkLocal c5667M c5667S 1) c5667tr.values = true := by
  decide +kernel
theorem c5667t_closed : every (GhostNGram.checkLocal c5667M c5667S 1) c5667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5667tl c5667tr (by decide +kernel) c5667tl_closed c5667tr_closed
noncomputable def c5667 : VerifiedNonhalting4 := ⟨c5667M,
  GhostNGram.check_neverHalts c5667M c5667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5667t_closed)⟩
noncomputable def c5668M : Machine 4 := unpackMachine4 23144679217
noncomputable def c5668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8cf2f3c83f2f034ccd00c00f1c3c7ccd
noncomputable def c5668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff003c0ffc3fcff8ffe33fbcfe0ffbffe
noncomputable def c5668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5668tl c5668tr
noncomputable def c5668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5668t⟩
theorem c5668tl_closed : every (GhostNGram.checkLocal c5668M c5668S 1) c5668tl.values = true := by
  decide +kernel
theorem c5668tr_closed : every (GhostNGram.checkLocal c5668M c5668S 1) c5668tr.values = true := by
  decide +kernel
theorem c5668t_closed : every (GhostNGram.checkLocal c5668M c5668S 1) c5668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5668tl c5668tr (by decide +kernel) c5668tl_closed c5668tr_closed
noncomputable def c5668 : VerifiedNonhalting4 := ⟨c5668M,
  GhostNGram.check_neverHalts c5668M c5668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5668t_closed)⟩
noncomputable def c5669M : Machine 4 := unpackMachine4 23784679217
noncomputable def c5669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcbcf20fcb0f2f3340f233cb0cdf0340cdc3c403030c00f13034ccd
noncomputable def c5669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ff03fc0cc03f30fcffe0ffb3fe33fbff203fb0fef3fbffe
noncomputable def c5669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5669tl c5669tr
noncomputable def c5669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5669t⟩
theorem c5669tl_closed : every (GhostNGram.checkLocal c5669M c5669S 1) c5669tl.values = true := by
  decide +kernel
theorem c5669tr_closed : every (GhostNGram.checkLocal c5669M c5669S 1) c5669tr.values = true := by
  decide +kernel
theorem c5669t_closed : every (GhostNGram.checkLocal c5669M c5669S 1) c5669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5669tl c5669tr (by decide +kernel) c5669tl_closed c5669tr_closed
noncomputable def c5669 : VerifiedNonhalting4 := ⟨c5669M,
  GhostNGram.check_neverHalts c5669M c5669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5669t_closed)⟩
noncomputable def c5670M : Machine 4 := unpackMachine4 23144751217
noncomputable def c5670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3c7c3d33f40f100c3030f0c4cf1
noncomputable def c5670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff3ffbffef00fcfe0fcbc3e33f83fe
noncomputable def c5670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5670tl c5670tr
noncomputable def c5670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5670t⟩
theorem c5670tl_closed : every (GhostNGram.checkLocal c5670M c5670S 1) c5670tl.values = true := by
  decide +kernel
theorem c5670tr_closed : every (GhostNGram.checkLocal c5670M c5670S 1) c5670tr.values = true := by
  decide +kernel
theorem c5670t_closed : every (GhostNGram.checkLocal c5670M c5670S 1) c5670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5670tl c5670tr (by decide +kernel) c5670tl_closed c5670tr_closed
noncomputable def c5670 : VerifiedNonhalting4 := ⟨c5670M,
  GhostNGram.check_neverHalts c5670M c5670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5670t_closed)⟩
noncomputable def c5671M : Machine 4 := unpackMachine4 23784751217
noncomputable def c5671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ffbc3333f83f2f0fbcfef3f7c3d33f7c3100c3c3003c7c32
noncomputable def c5671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5671t⟩
theorem c5671t_closed : every (GhostNGram.checkLocal c5671M c5671S 1) c5671t.values = true := by
  decide +kernel
noncomputable def c5671 : VerifiedNonhalting4 := ⟨c5671M,
  GhostNGram.check_neverHalts c5671M c5671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5671t_closed)⟩
noncomputable def c5672M : Machine 4 := unpackMachine4 23144759217
noncomputable def c5672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f4cf100c303003c7cf1
noncomputable def c5672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc03f0fcffe33fbcfe0ffbffe
noncomputable def c5672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5672tl c5672tr
noncomputable def c5672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5672t⟩
theorem c5672tl_closed : every (GhostNGram.checkLocal c5672M c5672S 1) c5672tl.values = true := by
  decide +kernel
theorem c5672tr_closed : every (GhostNGram.checkLocal c5672M c5672S 1) c5672tr.values = true := by
  decide +kernel
theorem c5672t_closed : every (GhostNGram.checkLocal c5672M c5672S 1) c5672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5672tl c5672tr (by decide +kernel) c5672tl_closed c5672tr_closed
noncomputable def c5672 : VerifiedNonhalting4 := ⟨c5672M,
  GhostNGram.check_neverHalts c5672M c5672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5672t_closed)⟩
noncomputable def c5673M : Machine 4 := unpackMachine4 23784759217
noncomputable def c5673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc3fe33fbcfef0cccfdf3f40f100c3c30f0f43f2
noncomputable def c5673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5673t⟩
theorem c5673t_closed : every (GhostNGram.checkLocal c5673M c5673S 1) c5673t.values = true := by
  decide +kernel
noncomputable def c5673 : VerifiedNonhalting4 := ⟨c5673M,
  GhostNGram.check_neverHalts c5673M c5673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5673t_closed)⟩
noncomputable def c5674M : Machine 4 := unpackMachine4 23147847217
noncomputable def c5674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfffffbc030ff8cfef3f8ffe0fcbcf1f0c80f100c303033c7c3e
noncomputable def c5674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5674t⟩
theorem c5674t_closed : every (GhostNGram.checkLocal c5674M c5674S 1) c5674t.values = true := by
  decide +kernel
noncomputable def c5674 : VerifiedNonhalting4 := ⟨c5674M,
  GhostNGram.check_neverHalts c5674M c5674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5674t_closed)⟩
noncomputable def c5675M : Machine 4 := unpackMachine4 23211847217
noncomputable def c5675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff0ff8cfef3fbc030fc8cf2f3c80f100c3031f0cbc3e
noncomputable def c5675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5675t⟩
theorem c5675t_closed : every (GhostNGram.checkLocal c5675M c5675S 1) c5675t.values = true := by
  decide +kernel
noncomputable def c5675 : VerifiedNonhalting4 := ⟨c5675M,
  GhostNGram.check_neverHalts c5675M c5675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5675t_closed)⟩
noncomputable def c5676M : Machine 4 := unpackMachine4 23467847337
noncomputable def c5676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccfff0f8cfe0ff80f1f0c8c0c00c000cf0303f2
noncomputable def c5676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5676t⟩
theorem c5676t_closed : every (GhostNGram.checkLocal c5676M c5676S 1) c5676t.values = true := by
  decide +kernel
noncomputable def c5676 : VerifiedNonhalting4 := ⟨c5676M,
  GhostNGram.check_neverHalts c5676M c5676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5676t_closed)⟩
noncomputable def c5677M : Machine 4 := unpackMachine4 23467847397
noncomputable def c5677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e03c83f230f80f100c0c0cf033c32
noncomputable def c5677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0ffc0333fbcfe0ff803f
noncomputable def c5677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c5677tl c5677tr
noncomputable def c5677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5677t⟩
theorem c5677tl_closed : every (GhostNGram.checkLocal c5677M c5677S 1) c5677tl.values = true := by
  decide +kernel
theorem c5677tr_closed : every (GhostNGram.checkLocal c5677M c5677S 1) c5677tr.values = true := by
  decide +kernel
theorem c5677t_closed : every (GhostNGram.checkLocal c5677M c5677S 1) c5677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c5677tl c5677tr (by decide +kernel) c5677tl_closed c5677tr_closed
noncomputable def c5677 : VerifiedNonhalting4 := ⟨c5677M,
  GhostNGram.check_neverHalts c5677M c5677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5677t_closed)⟩
noncomputable def c5678M : Machine 4 := unpackMachine4 23467847537
noncomputable def c5678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c5678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffefffbc0333fbcfef0c83f2f0f83fe
noncomputable def c5678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5678tl c5678tr
noncomputable def c5678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5678t⟩
theorem c5678tl_closed : every (GhostNGram.checkLocal c5678M c5678S 1) c5678tl.values = true := by
  decide +kernel
theorem c5678tr_closed : every (GhostNGram.checkLocal c5678M c5678S 1) c5678tr.values = true := by
  decide +kernel
theorem c5678t_closed : every (GhostNGram.checkLocal c5678M c5678S 1) c5678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5678tl c5678tr (by decide +kernel) c5678tl_closed c5678tr_closed
noncomputable def c5678 : VerifiedNonhalting4 := ⟨c5678M,
  GhostNGram.check_neverHalts c5678M c5678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5678t_closed)⟩
noncomputable def c5679M : Machine 4 := unpackMachine4 23467847597
noncomputable def c5679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33ffffe0ff8ffef00ccfe0fcbc3e03c403030f3c3cf0cbcfe
noncomputable def c5679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5679t⟩
theorem c5679t_closed : every (GhostNGram.checkLocal c5679M c5679S 1) c5679t.values = true := by
  decide +kernel
noncomputable def c5679 : VerifiedNonhalting4 := ⟨c5679M,
  GhostNGram.check_neverHalts c5679M c5679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5679t_closed)⟩
noncomputable def c5680M : Machine 4 := unpackMachine4 23787863217
noncomputable def c5680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2c3cbc3203c83f233370f1c03403100c3c3003c7ccd
noncomputable def c5680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ccffefff8c3f0ff8cfef3f80fe30fbc3ec3fb3fe
noncomputable def c5680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5680tl c5680tr
noncomputable def c5680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5680t⟩
theorem c5680tl_closed : every (GhostNGram.checkLocal c5680M c5680S 1) c5680tl.values = true := by
  decide +kernel
theorem c5680tr_closed : every (GhostNGram.checkLocal c5680M c5680S 1) c5680tr.values = true := by
  decide +kernel
theorem c5680t_closed : every (GhostNGram.checkLocal c5680M c5680S 1) c5680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5680tl c5680tr (by decide +kernel) c5680tl_closed c5680tr_closed
noncomputable def c5680 : VerifiedNonhalting4 := ⟨c5680M,
  GhostNGram.check_neverHalts c5680M c5680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5680t_closed)⟩
noncomputable def c5681M : Machine 4 := unpackMachine4 23787871217
noncomputable def c5681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8c32f0c83f2c3c4ccd00c3c3003c7ccd
noncomputable def c5681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefffbc33f3f83fec0fbc3e33fb3fe
noncomputable def c5681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5681tl c5681tr
noncomputable def c5681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5681t⟩
theorem c5681tl_closed : every (GhostNGram.checkLocal c5681M c5681S 1) c5681tl.values = true := by
  decide +kernel
theorem c5681tr_closed : every (GhostNGram.checkLocal c5681M c5681S 1) c5681tr.values = true := by
  decide +kernel
theorem c5681t_closed : every (GhostNGram.checkLocal c5681M c5681S 1) c5681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5681tl c5681tr (by decide +kernel) c5681tl_closed c5681tr_closed
noncomputable def c5681 : VerifiedNonhalting4 := ⟨c5681M,
  GhostNGram.check_neverHalts c5681M c5681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5681t_closed)⟩
noncomputable def c5682M : Machine 4 := unpackMachine4 23787879217
noncomputable def c5682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc3233c8ccd00c3c3003c7ccd
noncomputable def c5682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ff03ff0fc3fef0f8cfef3fbc33
noncomputable def c5682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5682tl c5682tr
noncomputable def c5682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5682t⟩
theorem c5682tl_closed : every (GhostNGram.checkLocal c5682M c5682S 1) c5682tl.values = true := by
  decide +kernel
theorem c5682tr_closed : every (GhostNGram.checkLocal c5682M c5682S 1) c5682tr.values = true := by
  decide +kernel
theorem c5682t_closed : every (GhostNGram.checkLocal c5682M c5682S 1) c5682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5682tl c5682tr (by decide +kernel) c5682tl_closed c5682tr_closed
noncomputable def c5682 : VerifiedNonhalting4 := ⟨c5682M,
  GhostNGram.check_neverHalts c5682M c5682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5682t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c5683M : Machine 4 := unpackMachine4 23787903217
noncomputable def c5683tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xec678c61f800000003281ec66fd51f83b19ea987e0ec674c61f83b19e1fa7d0ec67a7e9f43b19807a7d0000000006016748000180ec6747e9f43b198f547e0
noncomputable def c5683tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbf623d3f536fd8bf4fd4dbf63aa3f536fd8d30fd4dbf638c3f53417ed1faa4505fb87ea917ab38003d2500018c60a06fd5807aa1d05fa3d530b417ee9faa45
noncomputable def c5683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87130753) c5683tll c5683tlr
noncomputable def c5683trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2f4c63ad800be318eb6000001b6e78000630db9e002e000fad8000006538200018c14e0800bea98c7500014c6317400bbf54c75bf560000e0817e800058e
noncomputable def c5683trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2fd8d3189e3bf638c6278efd88f549e3bf62fd5278efd8ea989e3000e000da5c003d31869705fb4c6238817ee3188e2eace000120c003e318697
noncomputable def c5683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102788335842) c5683trl c5683trr
noncomputable def c5683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 111774813) c5683tl c5683tr
noncomputable def c5683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xd3f587ea8fd007ac6314c6354c3f541ea8fd3c7a7e30fa61faa3c0018000), (unpackWindows 6 3 5 0x17e8017bf637eafab38000), c5683t⟩
theorem c5683tll_closed : every (GhostNGram.checkLocal c5683M c5683S 2) c5683tll.values = true := by
  decide +kernel
theorem c5683tlr_closed : every (GhostNGram.checkLocal c5683M c5683S 2) c5683tlr.values = true := by
  decide +kernel
theorem c5683tl_closed : every (GhostNGram.checkLocal c5683M c5683S 2) c5683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87130753) c5683tll c5683tlr (by decide +kernel) c5683tll_closed c5683tlr_closed
theorem c5683trl_closed : every (GhostNGram.checkLocal c5683M c5683S 2) c5683trl.values = true := by
  decide +kernel
theorem c5683trr_closed : every (GhostNGram.checkLocal c5683M c5683S 2) c5683trr.values = true := by
  decide +kernel
theorem c5683tr_closed : every (GhostNGram.checkLocal c5683M c5683S 2) c5683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102788335842) c5683trl c5683trr (by decide +kernel) c5683trl_closed c5683trr_closed
theorem c5683t_closed : every (GhostNGram.checkLocal c5683M c5683S 2) c5683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 111774813) c5683tl c5683tr (by decide +kernel) c5683tl_closed c5683tr_closed
noncomputable def c5683 : VerifiedNonhalting4 := ⟨c5683M,
  GhostNGram.check_neverHalts c5683M c5683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5683t_closed)⟩
noncomputable def c5684M : Machine 4 := unpackMachine4 23787911217
noncomputable def c5684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0c8cf2f3c8ccd00c3c3003c7ccd
noncomputable def c5684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ffbc33f0fccfe0cf8f3efcfbcfe
noncomputable def c5684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c5684tl c5684tr
noncomputable def c5684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5684t⟩
theorem c5684tl_closed : every (GhostNGram.checkLocal c5684M c5684S 1) c5684tl.values = true := by
  decide +kernel
theorem c5684tr_closed : every (GhostNGram.checkLocal c5684M c5684S 1) c5684tr.values = true := by
  decide +kernel
theorem c5684t_closed : every (GhostNGram.checkLocal c5684M c5684S 1) c5684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c5684tl c5684tr (by decide +kernel) c5684tl_closed c5684tr_closed
noncomputable def c5684 : VerifiedNonhalting4 := ⟨c5684M,
  GhostNGram.check_neverHalts c5684M c5684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5684t_closed)⟩
noncomputable def c5685M : Machine 4 := unpackMachine4 23787919217
noncomputable def c5685tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfbf33efc0f803f23c0f8333e3c3cbf0cdfc0c800f1000c3f0303c337f0f2
noncomputable def c5685tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33f0c3fc333ffc0cff03f3ccfcfcfeff3f80cfe3c3fbf0fe0f3f803fe
noncomputable def c5685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c5685tl c5685tr
noncomputable def c5685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c5685t⟩
theorem c5685tl_closed : every (GhostNGram.checkLocal c5685M c5685S 2) c5685tl.values = true := by
  decide +kernel
theorem c5685tr_closed : every (GhostNGram.checkLocal c5685M c5685S 2) c5685tr.values = true := by
  decide +kernel
theorem c5685t_closed : every (GhostNGram.checkLocal c5685M c5685S 2) c5685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c5685tl c5685tr (by decide +kernel) c5685tl_closed c5685tr_closed
noncomputable def c5685 : VerifiedNonhalting4 := ⟨c5685M,
  GhostNGram.check_neverHalts c5685M c5685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5685t_closed)⟩
noncomputable def c5686M : Machine 4 := unpackMachine4 23787943217
noncomputable def c5686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ffbc3333f83f2f0fbcfef3f7c3d33f7c3100c3c3003c7c32
noncomputable def c5686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5686t⟩
theorem c5686t_closed : every (GhostNGram.checkLocal c5686M c5686S 1) c5686t.values = true := by
  decide +kernel
noncomputable def c5686 : VerifiedNonhalting4 := ⟨c5686M,
  GhostNGram.check_neverHalts c5686M c5686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5686t_closed)⟩
noncomputable def c5687M : Machine 4 := unpackMachine4 23787951217
noncomputable def c5687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccfff0f8cfe0ffbcfdf0c80f100c3c3033f43f2
noncomputable def c5687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5687t⟩
theorem c5687t_closed : every (GhostNGram.checkLocal c5687M c5687S 1) c5687t.values = true := by
  decide +kernel
noncomputable def c5687 : VerifiedNonhalting4 := ⟨c5687M,
  GhostNGram.check_neverHalts c5687M c5687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5687t_closed)⟩
noncomputable def c5688M : Machine 4 := unpackMachine4 23787959217
noncomputable def c5688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff0ff8cfef3fbc330fcbcfdf0c80f100c3c3033f7c3e
noncomputable def c5688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5688t⟩
theorem c5688t_closed : every (GhostNGram.checkLocal c5688M c5688S 1) c5688t.values = true := by
  decide +kernel
noncomputable def c5688 : VerifiedNonhalting4 := ⟨c5688M,
  GhostNGram.check_neverHalts c5688M c5688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5688t_closed)⟩
noncomputable def c5689M : Machine 4 := unpackMachine4 23787983217
noncomputable def c5689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c5689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffffbc3333fc3fef0f8cfef3f8ffe
noncomputable def c5689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5689tl c5689tr
noncomputable def c5689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5689t⟩
theorem c5689tl_closed : every (GhostNGram.checkLocal c5689M c5689S 1) c5689tl.values = true := by
  decide +kernel
theorem c5689tr_closed : every (GhostNGram.checkLocal c5689M c5689S 1) c5689tr.values = true := by
  decide +kernel
theorem c5689t_closed : every (GhostNGram.checkLocal c5689M c5689S 1) c5689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5689tl c5689tr (by decide +kernel) c5689tl_closed c5689tr_closed
noncomputable def c5689 : VerifiedNonhalting4 := ⟨c5689M,
  GhostNGram.check_neverHalts c5689M c5689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5689t_closed)⟩
noncomputable def c5690M : Machine 4 := unpackMachine4 23787991217
noncomputable def c5690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfffffbc330ff8cfef3f8ffe0fcbcfdf0c80f100c3c3033f7c3e
noncomputable def c5690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5690t⟩
theorem c5690t_closed : every (GhostNGram.checkLocal c5690M c5690S 1) c5690t.values = true := by
  decide +kernel
noncomputable def c5690 : VerifiedNonhalting4 := ⟨c5690M,
  GhostNGram.check_neverHalts c5690M c5690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5690t_closed)⟩
noncomputable def c5691M : Machine 4 := unpackMachine4 23787999217
noncomputable def c5691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0c83f2f0f8cfd00c3c3003c7cfd
noncomputable def c5691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc330ff8ffefff8cff
noncomputable def c5691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c5691tl c5691tr
noncomputable def c5691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5691t⟩
theorem c5691tl_closed : every (GhostNGram.checkLocal c5691M c5691S 1) c5691tl.values = true := by
  decide +kernel
theorem c5691tr_closed : every (GhostNGram.checkLocal c5691M c5691S 1) c5691tr.values = true := by
  decide +kernel
theorem c5691t_closed : every (GhostNGram.checkLocal c5691M c5691S 1) c5691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c5691tl c5691tr (by decide +kernel) c5691tl_closed c5691tr_closed
noncomputable def c5691 : VerifiedNonhalting4 := ⟨c5691M,
  GhostNGram.check_neverHalts c5691M c5691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5691t_closed)⟩
noncomputable def c5692M : Machine 4 := unpackMachine4 23851847217
noncomputable def c5692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333fccfef3f83fef0c83f200c3c3103c7c3e
noncomputable def c5692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5692t⟩
theorem c5692t_closed : every (GhostNGram.checkLocal c5692M c5692S 1) c5692t.values = true := by
  decide +kernel
noncomputable def c5692 : VerifiedNonhalting4 := ⟨c5692M,
  GhostNGram.check_neverHalts c5692M c5692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5692t_closed)⟩
noncomputable def c5693M : Machine 4 := unpackMachine4 24107847337
noncomputable def c5693tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330f0cfc33c0c00c000c303030c
noncomputable def c5693tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf20fcbc323f33fcc03c7f32
noncomputable def c5693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c5693tll c5693tlr
noncomputable def c5693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fffcfc3f33fff33fffbc330ffbf3e33fbcfe3ffbcf3
noncomputable def c5693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c5693tl c5693tr
noncomputable def c5693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5693t⟩
theorem c5693tll_closed : every (GhostNGram.checkLocal c5693M c5693S 1) c5693tll.values = true := by
  decide +kernel
theorem c5693tlr_closed : every (GhostNGram.checkLocal c5693M c5693S 1) c5693tlr.values = true := by
  decide +kernel
theorem c5693tl_closed : every (GhostNGram.checkLocal c5693M c5693S 1) c5693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c5693tll c5693tlr (by decide +kernel) c5693tll_closed c5693tlr_closed
theorem c5693tr_closed : every (GhostNGram.checkLocal c5693M c5693S 1) c5693tr.values = true := by
  decide +kernel
theorem c5693t_closed : every (GhostNGram.checkLocal c5693M c5693S 1) c5693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c5693tl c5693tr (by decide +kernel) c5693tl_closed c5693tr_closed
noncomputable def c5693 : VerifiedNonhalting4 := ⟨c5693M,
  GhostNGram.check_neverHalts c5693M c5693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5693t_closed)⟩
noncomputable def c5694M : Machine 4 := unpackMachine4 24107847397
noncomputable def c5694tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc80f1f0c8fcc00c0cccf333fcc
noncomputable def c5694tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcf8c3ef3c83f2ffcbc3e
noncomputable def c5694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5694tll c5694tlr
noncomputable def c5694trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfffef3f83fe3ffbc33
noncomputable def c5694trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c5694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c5694trl c5694trr
noncomputable def c5694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5694tl c5694tr
noncomputable def c5694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5694t⟩
theorem c5694tll_closed : every (GhostNGram.checkLocal c5694M c5694S 1) c5694tll.values = true := by
  decide +kernel
theorem c5694tlr_closed : every (GhostNGram.checkLocal c5694M c5694S 1) c5694tlr.values = true := by
  decide +kernel
theorem c5694tl_closed : every (GhostNGram.checkLocal c5694M c5694S 1) c5694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5694tll c5694tlr (by decide +kernel) c5694tll_closed c5694tlr_closed
theorem c5694trl_closed : every (GhostNGram.checkLocal c5694M c5694S 1) c5694trl.values = true := by
  decide +kernel
theorem c5694trr_closed : every (GhostNGram.checkLocal c5694M c5694S 1) c5694trr.values = true := by
  decide +kernel
theorem c5694tr_closed : every (GhostNGram.checkLocal c5694M c5694S 1) c5694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c5694trl c5694trr (by decide +kernel) c5694trl_closed c5694trr_closed
theorem c5694t_closed : every (GhostNGram.checkLocal c5694M c5694S 1) c5694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5694tl c5694tr (by decide +kernel) c5694tl_closed c5694tr_closed
noncomputable def c5694 : VerifiedNonhalting4 := ⟨c5694M,
  GhostNGram.check_neverHalts c5694M c5694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5694t_closed)⟩
noncomputable def c5695M : Machine 4 := unpackMachine4 24107847537
noncomputable def c5695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c5695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffffbc3333fc3fef0f8cfef3f8ffe
noncomputable def c5695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5695tl c5695tr
noncomputable def c5695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5695t⟩
theorem c5695tl_closed : every (GhostNGram.checkLocal c5695M c5695S 1) c5695tl.values = true := by
  decide +kernel
theorem c5695tr_closed : every (GhostNGram.checkLocal c5695M c5695S 1) c5695tr.values = true := by
  decide +kernel
theorem c5695t_closed : every (GhostNGram.checkLocal c5695M c5695S 1) c5695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5695tl c5695tr (by decide +kernel) c5695tl_closed c5695tr_closed
noncomputable def c5695 : VerifiedNonhalting4 := ⟨c5695M,
  GhostNGram.check_neverHalts c5695M c5695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5695t_closed)⟩
noncomputable def c5696M : Machine 4 := unpackMachine4 24107847597
noncomputable def c5696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f83f2f0f80f100c0cfcf3f3c32
noncomputable def c5696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc330ff8ffefff8cff
noncomputable def c5696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c5696tl c5696tr
noncomputable def c5696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5696t⟩
theorem c5696tl_closed : every (GhostNGram.checkLocal c5696M c5696S 1) c5696tl.values = true := by
  decide +kernel
theorem c5696tr_closed : every (GhostNGram.checkLocal c5696M c5696S 1) c5696tr.values = true := by
  decide +kernel
theorem c5696t_closed : every (GhostNGram.checkLocal c5696M c5696S 1) c5696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c5696tl c5696tr (by decide +kernel) c5696tl_closed c5696tr_closed
noncomputable def c5696 : VerifiedNonhalting4 := ⟨c5696M,
  GhostNGram.check_neverHalts c5696M c5696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5696t_closed)⟩
noncomputable def c5697M : Machine 4 := unpackMachine4 23807047297
noncomputable def c5697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff8ff233f83fe03c4cf200c0ccc3f303f2
noncomputable def c5697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffc0ffc3fc3ffcff
noncomputable def c5697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c5697tl c5697tr
noncomputable def c5697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5697t⟩
theorem c5697tl_closed : every (GhostNGram.checkLocal c5697M c5697S 1) c5697tl.values = true := by
  decide +kernel
theorem c5697tr_closed : every (GhostNGram.checkLocal c5697M c5697S 1) c5697tr.values = true := by
  decide +kernel
theorem c5697t_closed : every (GhostNGram.checkLocal c5697M c5697S 1) c5697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c5697tl c5697tr (by decide +kernel) c5697tl_closed c5697tr_closed
noncomputable def c5697 : VerifiedNonhalting4 := ⟨c5697M,
  GhostNGram.check_neverHalts c5697M c5697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5697t_closed)⟩
noncomputable def c5698M : Machine 4 := unpackMachine4 23807047477
noncomputable def c5698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ffbffe0fcc3f2f0f8ffc00c0cfc03c7cfe
noncomputable def c5698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5698t⟩
theorem c5698t_closed : every (GhostNGram.checkLocal c5698M c5698S 1) c5698t.values = true := by
  decide +kernel
noncomputable def c5698 : VerifiedNonhalting4 := ⟨c5698M,
  GhostNGram.check_neverHalts c5698M c5698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5698t_closed)⟩
noncomputable def c5699M : Machine 4 := unpackMachine4 23807047497
noncomputable def c5699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff0ff83f233f8ffc00c0cfc03c4ffe
noncomputable def c5699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5699t⟩
theorem c5699t_closed : every (GhostNGram.checkLocal c5699M c5699S 1) c5699t.values = true := by
  decide +kernel
noncomputable def c5699 : VerifiedNonhalting4 := ⟨c5699M,
  GhostNGram.check_neverHalts c5699M c5699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5699t_closed)⟩
noncomputable def c5700M : Machine 4 := unpackMachine4 24405447277
noncomputable def c5700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0c0ce0f38cff00380f10fc80cc00c03300f3030e
noncomputable def c5700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c5700t⟩
theorem c5700t_closed : every (GhostNGram.checkLocal c5700M c5700S 1) c5700t.values = true := by
  decide +kernel
noncomputable def c5700 : VerifiedNonhalting4 := ⟨c5700M,
  GhostNGram.check_neverHalts c5700M c5700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5700t_closed)⟩
noncomputable def c5701M : Machine 4 := unpackMachine4 24408647277
noncomputable def c5701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe03c40f20fc803100c00cc0f30331
noncomputable def c5701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcc3f03383ce0f0cf3f
noncomputable def c5701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c5701tl c5701tr
noncomputable def c5701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c5701t⟩
theorem c5701tl_closed : every (GhostNGram.checkLocal c5701M c5701S 1) c5701tl.values = true := by
  decide +kernel
theorem c5701tr_closed : every (GhostNGram.checkLocal c5701M c5701S 1) c5701tr.values = true := by
  decide +kernel
theorem c5701t_closed : every (GhostNGram.checkLocal c5701M c5701S 1) c5701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c5701tl c5701tr (by decide +kernel) c5701tl_closed c5701tr_closed
noncomputable def c5701 : VerifiedNonhalting4 := ⟨c5701M,
  GhostNGram.check_neverHalts c5701M c5701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5701t_closed)⟩
noncomputable def c5702M : Machine 4 := unpackMachine4 24437447277
noncomputable def c5702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0ff803e03f83c30fc43cc03c43f000c00f003303f2
noncomputable def c5702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5702t⟩
theorem c5702t_closed : every (GhostNGram.checkLocal c5702M c5702S 1) c5702t.values = true := by
  decide +kernel
noncomputable def c5702 : VerifiedNonhalting4 := ⟨c5702M,
  GhostNGram.check_neverHalts c5702M c5702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5702t_closed)⟩
noncomputable def c5703M : Machine 4 := unpackMachine4 24440647277
noncomputable def c5703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3c303f83fe33fc3f10fc83cc00c00cc03c403e
noncomputable def c5703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5703t⟩
theorem c5703t_closed : every (GhostNGram.checkLocal c5703M c5703S 1) c5703t.values = true := by
  decide +kernel
noncomputable def c5703 : VerifiedNonhalting4 := ⟨c5703M,
  GhostNGram.check_neverHalts c5703M c5703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5703t_closed)⟩
noncomputable def c5704M : Machine 4 := unpackMachine4 24405447377
noncomputable def c5704tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3330cc030c0cf0330f0cfc033000c3030ccc000c
noncomputable def c5704tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100c8cf1f3c4ff10f333ccfc300ccc3300f1
noncomputable def c5704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c5704tll c5704tlr
noncomputable def c5704trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfceff38c0ef0383cefcc83f2f0c83323cc800e
noncomputable def c5704trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcfc3ff0ccff330fcc3f00cf03fc0c3c3
noncomputable def c5704tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c5704trl c5704trr
noncomputable def c5704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c5704tl c5704tr
noncomputable def c5704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5704t⟩
theorem c5704tll_closed : every (GhostNGram.checkLocal c5704M c5704S 1) c5704tll.values = true := by
  decide +kernel
theorem c5704tlr_closed : every (GhostNGram.checkLocal c5704M c5704S 1) c5704tlr.values = true := by
  decide +kernel
theorem c5704tl_closed : every (GhostNGram.checkLocal c5704M c5704S 1) c5704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c5704tll c5704tlr (by decide +kernel) c5704tll_closed c5704tlr_closed
theorem c5704trl_closed : every (GhostNGram.checkLocal c5704M c5704S 1) c5704trl.values = true := by
  decide +kernel
theorem c5704trr_closed : every (GhostNGram.checkLocal c5704M c5704S 1) c5704trr.values = true := by
  decide +kernel
theorem c5704tr_closed : every (GhostNGram.checkLocal c5704M c5704S 1) c5704tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c5704trl c5704trr (by decide +kernel) c5704trl_closed c5704trr_closed
theorem c5704t_closed : every (GhostNGram.checkLocal c5704M c5704S 1) c5704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c5704tl c5704tr (by decide +kernel) c5704tl_closed c5704tr_closed
noncomputable def c5704 : VerifiedNonhalting4 := ⟨c5704M,
  GhostNGram.check_neverHalts c5704M c5704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5704t_closed)⟩
noncomputable def c5705M : Machine 4 := unpackMachine4 24437447377
noncomputable def c5705tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c5705tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc4cf1f3c43f13f33fccf3303cccf300f1
noncomputable def c5705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c5705tll c5705tlr
noncomputable def c5705trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe3ff833e3cfbf3e3ccbf3230cbc320cc83f2
noncomputable def c5705trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffffc333fc3fff30c3c3f00ff03330cfc3
noncomputable def c5705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c5705trl c5705trr
noncomputable def c5705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c5705tl c5705tr
noncomputable def c5705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5705t⟩
theorem c5705tll_closed : every (GhostNGram.checkLocal c5705M c5705S 1) c5705tll.values = true := by
  decide +kernel
theorem c5705tlr_closed : every (GhostNGram.checkLocal c5705M c5705S 1) c5705tlr.values = true := by
  decide +kernel
theorem c5705tl_closed : every (GhostNGram.checkLocal c5705M c5705S 1) c5705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c5705tll c5705tlr (by decide +kernel) c5705tll_closed c5705tlr_closed
theorem c5705trl_closed : every (GhostNGram.checkLocal c5705M c5705S 1) c5705trl.values = true := by
  decide +kernel
theorem c5705trr_closed : every (GhostNGram.checkLocal c5705M c5705S 1) c5705trr.values = true := by
  decide +kernel
theorem c5705tr_closed : every (GhostNGram.checkLocal c5705M c5705S 1) c5705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c5705trl c5705trr (by decide +kernel) c5705trl_closed c5705trr_closed
theorem c5705t_closed : every (GhostNGram.checkLocal c5705M c5705S 1) c5705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c5705tl c5705tr (by decide +kernel) c5705tl_closed c5705tr_closed
noncomputable def c5705 : VerifiedNonhalting4 := ⟨c5705M,
  GhostNGram.check_neverHalts c5705M c5705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5705t_closed)⟩
noncomputable def c5706M : Machine 4 := unpackMachine4 24386295437
noncomputable def c5706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcfcf00fc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c5706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0ffcd0fc8cff0f34ccdf337ffc0ff0ffc03c4fcd
noncomputable def c5706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c5706tl c5706tr
noncomputable def c5706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5706t⟩
theorem c5706tl_closed : every (GhostNGram.checkLocal c5706M c5706S 1) c5706tl.values = true := by
  decide +kernel
theorem c5706tr_closed : every (GhostNGram.checkLocal c5706M c5706S 1) c5706tr.values = true := by
  decide +kernel
theorem c5706t_closed : every (GhostNGram.checkLocal c5706M c5706S 1) c5706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c5706tl c5706tr (by decide +kernel) c5706tl_closed c5706tr_closed
noncomputable def c5706 : VerifiedNonhalting4 := ⟨c5706M,
  GhostNGram.check_neverHalts c5706M c5706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5706t_closed)⟩
noncomputable def c5707M : Machine 4 := unpackMachine4 24386303437
noncomputable def c5707tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c5707tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c4ffc33f3cfc0ff3ffc
noncomputable def c5707tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c5707tll c5707tlr
noncomputable def c5707trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f37f0df03430d3c34ccd
noncomputable def c5707trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcf3f0fc83c330fc0ff
noncomputable def c5707tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5707trl c5707trr
noncomputable def c5707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c5707tl c5707tr
noncomputable def c5707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5707t⟩
theorem c5707tll_closed : every (GhostNGram.checkLocal c5707M c5707S 1) c5707tll.values = true := by
  decide +kernel
theorem c5707tlr_closed : every (GhostNGram.checkLocal c5707M c5707S 1) c5707tlr.values = true := by
  decide +kernel
theorem c5707tl_closed : every (GhostNGram.checkLocal c5707M c5707S 1) c5707tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c5707tll c5707tlr (by decide +kernel) c5707tll_closed c5707tlr_closed
theorem c5707trl_closed : every (GhostNGram.checkLocal c5707M c5707S 1) c5707trl.values = true := by
  decide +kernel
theorem c5707trr_closed : every (GhostNGram.checkLocal c5707M c5707S 1) c5707trr.values = true := by
  decide +kernel
theorem c5707tr_closed : every (GhostNGram.checkLocal c5707M c5707S 1) c5707tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5707trl c5707trr (by decide +kernel) c5707trl_closed c5707trr_closed
theorem c5707t_closed : every (GhostNGram.checkLocal c5707M c5707S 1) c5707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c5707tl c5707tr (by decide +kernel) c5707tl_closed c5707tr_closed
noncomputable def c5707 : VerifiedNonhalting4 := ⟨c5707M,
  GhostNGram.check_neverHalts c5707M c5707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5707t_closed)⟩
noncomputable def c5708M : Machine 4 := unpackMachine4 24386319437
noncomputable def c5708tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c5708tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c5708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c5708tll c5708tlr
noncomputable def c5708trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcdff343f23337ccd03c43f103343cd
noncomputable def c5708trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0f0c33f3cfccff
noncomputable def c5708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c5708trl c5708trr
noncomputable def c5708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c5708tl c5708tr
noncomputable def c5708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5708t⟩
theorem c5708tll_closed : every (GhostNGram.checkLocal c5708M c5708S 1) c5708tll.values = true := by
  decide +kernel
theorem c5708tlr_closed : every (GhostNGram.checkLocal c5708M c5708S 1) c5708tlr.values = true := by
  decide +kernel
theorem c5708tl_closed : every (GhostNGram.checkLocal c5708M c5708S 1) c5708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c5708tll c5708tlr (by decide +kernel) c5708tll_closed c5708tlr_closed
theorem c5708trl_closed : every (GhostNGram.checkLocal c5708M c5708S 1) c5708trl.values = true := by
  decide +kernel
theorem c5708trr_closed : every (GhostNGram.checkLocal c5708M c5708S 1) c5708trr.values = true := by
  decide +kernel
theorem c5708tr_closed : every (GhostNGram.checkLocal c5708M c5708S 1) c5708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c5708trl c5708trr (by decide +kernel) c5708trl_closed c5708trr_closed
theorem c5708t_closed : every (GhostNGram.checkLocal c5708M c5708S 1) c5708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c5708tl c5708tr (by decide +kernel) c5708tl_closed c5708tr_closed
noncomputable def c5708 : VerifiedNonhalting4 := ⟨c5708M,
  GhostNGram.check_neverHalts c5708M c5708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5708t_closed)⟩
noncomputable def c5709M : Machine 4 := unpackMachine4 24386375437
noncomputable def c5709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c5709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f203c4cfdf3f43c3
noncomputable def c5709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c5709tl c5709tr
noncomputable def c5709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5709t⟩
theorem c5709tl_closed : every (GhostNGram.checkLocal c5709M c5709S 1) c5709tl.values = true := by
  decide +kernel
theorem c5709tr_closed : every (GhostNGram.checkLocal c5709M c5709S 1) c5709tr.values = true := by
  decide +kernel
theorem c5709t_closed : every (GhostNGram.checkLocal c5709M c5709S 1) c5709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c5709tl c5709tr (by decide +kernel) c5709tl_closed c5709tr_closed
noncomputable def c5709 : VerifiedNonhalting4 := ⟨c5709M,
  GhostNGram.check_neverHalts c5709M c5709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5709t_closed)⟩
noncomputable def c5710M : Machine 4 := unpackMachine4 24386383437
noncomputable def c5710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c5710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3c333fc3ff3ff7ffd33f7cfd0ff43f2
noncomputable def c5710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5710tl c5710tr
noncomputable def c5710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5710t⟩
theorem c5710tl_closed : every (GhostNGram.checkLocal c5710M c5710S 1) c5710tl.values = true := by
  decide +kernel
theorem c5710tr_closed : every (GhostNGram.checkLocal c5710M c5710S 1) c5710tr.values = true := by
  decide +kernel
theorem c5710t_closed : every (GhostNGram.checkLocal c5710M c5710S 1) c5710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5710tl c5710tr (by decide +kernel) c5710tl_closed c5710tr_closed
noncomputable def c5710 : VerifiedNonhalting4 := ⟨c5710M,
  GhostNGram.check_neverHalts c5710M c5710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5710t_closed)⟩
noncomputable def c5711M : Machine 4 := unpackMachine4 24386263457
noncomputable def c5711tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c43fc00c00fcc3f33fc
noncomputable def c5711tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf370cdc034c0d0334ccd
noncomputable def c5711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c5711tll c5711tlr
noncomputable def c5711trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f0f3c33f0f3f2c3c8cf20fc8ff2
noncomputable def c5711trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c5711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c5711trl c5711trr
noncomputable def c5711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5711tl c5711tr
noncomputable def c5711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c5711t⟩
theorem c5711tll_closed : every (GhostNGram.checkLocal c5711M c5711S 1) c5711tll.values = true := by
  decide +kernel
theorem c5711tlr_closed : every (GhostNGram.checkLocal c5711M c5711S 1) c5711tlr.values = true := by
  decide +kernel
theorem c5711tl_closed : every (GhostNGram.checkLocal c5711M c5711S 1) c5711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c5711tll c5711tlr (by decide +kernel) c5711tll_closed c5711tlr_closed
theorem c5711trl_closed : every (GhostNGram.checkLocal c5711M c5711S 1) c5711trl.values = true := by
  decide +kernel
theorem c5711trr_closed : every (GhostNGram.checkLocal c5711M c5711S 1) c5711trr.values = true := by
  decide +kernel
theorem c5711tr_closed : every (GhostNGram.checkLocal c5711M c5711S 1) c5711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c5711trl c5711trr (by decide +kernel) c5711trl_closed c5711trr_closed
theorem c5711t_closed : every (GhostNGram.checkLocal c5711M c5711S 1) c5711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5711tl c5711tr (by decide +kernel) c5711tl_closed c5711tr_closed
noncomputable def c5711 : VerifiedNonhalting4 := ⟨c5711M,
  GhostNGram.check_neverHalts c5711M c5711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5711t_closed)⟩
noncomputable def c5712M : Machine 4 := unpackMachine4 24386303457
noncomputable def c5712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334c0d0c34f0d00c40f100c00fc0ff000d
noncomputable def c5712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcc3f03c83f20f0cf3f
noncomputable def c5712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5712tl c5712tr
noncomputable def c5712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c5712t⟩
theorem c5712tl_closed : every (GhostNGram.checkLocal c5712M c5712S 1) c5712tl.values = true := by
  decide +kernel
theorem c5712tr_closed : every (GhostNGram.checkLocal c5712M c5712S 1) c5712tr.values = true := by
  decide +kernel
theorem c5712t_closed : every (GhostNGram.checkLocal c5712M c5712S 1) c5712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5712tl c5712tr (by decide +kernel) c5712tl_closed c5712tr_closed
noncomputable def c5712 : VerifiedNonhalting4 := ⟨c5712M,
  GhostNGram.check_neverHalts c5712M c5712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5712t_closed)⟩
noncomputable def c5713M : Machine 4 := unpackMachine4 24386359457
noncomputable def c5713t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff03f0cf03f0c3fc30fd000c003fc003c403f2
noncomputable def c5713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c5713t⟩
theorem c5713t_closed : every (GhostNGram.checkLocal c5713M c5713S 2) c5713t.values = true := by
  decide +kernel
noncomputable def c5713 : VerifiedNonhalting4 := ⟨c5713M,
  GhostNGram.check_neverHalts c5713M c5713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5713t_closed)⟩
noncomputable def c5714M : Machine 4 := unpackMachine4 24386375457
noncomputable def c5714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fc83c333fcc3d33f43fc00c00fc03c4ffd
noncomputable def c5714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5714t⟩
theorem c5714t_closed : every (GhostNGram.checkLocal c5714M c5714S 1) c5714t.values = true := by
  decide +kernel
noncomputable def c5714 : VerifiedNonhalting4 := ⟨c5714M,
  GhostNGram.check_neverHalts c5714M c5714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5714t_closed)⟩
noncomputable def c5715M : Machine 4 := unpackMachine4 24386383457
noncomputable def c5715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fc83fd3ff43c303f43f130f43fc00c00fc03c4cfd
noncomputable def c5715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5715t⟩
theorem c5715t_closed : every (GhostNGram.checkLocal c5715M c5715S 1) c5715t.values = true := by
  decide +kernel
noncomputable def c5715 : VerifiedNonhalting4 := ⟨c5715M,
  GhostNGram.check_neverHalts c5715M c5715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5715t_closed)⟩
noncomputable def c5716M : Machine 4 := unpackMachine4 24386399457
noncomputable def c5716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fc83c333fcc3d33f43fc00c00fc03c4ffd
noncomputable def c5716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5716t⟩
theorem c5716t_closed : every (GhostNGram.checkLocal c5716M c5716S 1) c5716t.values = true := by
  decide +kernel
noncomputable def c5716 : VerifiedNonhalting4 := ⟨c5716M,
  GhostNGram.check_neverHalts c5716M c5716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5716t_closed)⟩
noncomputable def c5717M : Machine 4 := unpackMachine4 24405447477
noncomputable def c5717t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff00ffc30ce03f0cf03f003c430f2000c0033c00ff003f2
noncomputable def c5717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c5717t⟩
theorem c5717t_closed : every (GhostNGram.checkLocal c5717M c5717S 2) c5717t.values = true := by
  decide +kernel
noncomputable def c5717 : VerifiedNonhalting4 := ⟨c5717M,
  GhostNGram.check_neverHalts c5717M c5717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5717t_closed)⟩
noncomputable def c5718M : Machine 4 := unpackMachine4 24437447477
noncomputable def c5718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3ff83c333fc3f230f83fc00c00fc03c4cfe
noncomputable def c5718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5718t⟩
theorem c5718t_closed : every (GhostNGram.checkLocal c5718M c5718S 1) c5718t.values = true := by
  decide +kernel
noncomputable def c5718 : VerifiedNonhalting4 := ⟨c5718M,
  GhostNGram.check_neverHalts c5718M c5718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5718t_closed)⟩
noncomputable def c5719M : Machine 4 := unpackMachine4 24386247497
noncomputable def c5719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcc3f03fccff03c43f200c00fc0ff03c3
noncomputable def c5719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5719t⟩
theorem c5719t_closed : every (GhostNGram.checkLocal c5719M c5719S 1) c5719t.values = true := by
  decide +kernel
noncomputable def c5719 : VerifiedNonhalting4 := ⟨c5719M,
  GhostNGram.check_neverHalts c5719M c5719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5719t_closed)⟩
noncomputable def c5720M : Machine 4 := unpackMachine4 24450255377
noncomputable def c5720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccb0320ccb3cdc3343cd00cb00d03c70f10f3003000300ccc0c40cd
noncomputable def c5720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ffc3f33fc3ffcf0ccc30f0cff20fcb3f2300cfc3
noncomputable def c5720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c5720tl c5720tr
noncomputable def c5720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c5720t⟩
theorem c5720tl_closed : every (GhostNGram.checkLocal c5720M c5720S 1) c5720tl.values = true := by
  decide +kernel
theorem c5720tr_closed : every (GhostNGram.checkLocal c5720M c5720S 1) c5720tr.values = true := by
  decide +kernel
theorem c5720t_closed : every (GhostNGram.checkLocal c5720M c5720S 1) c5720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c5720tl c5720tr (by decide +kernel) c5720tl_closed c5720tr_closed
noncomputable def c5720 : VerifiedNonhalting4 := ⟨c5720M,
  GhostNGram.check_neverHalts c5720M c5720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5720t_closed)⟩
noncomputable def c5721M : Machine 4 := unpackMachine4 24450255497
noncomputable def c5721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c40cd0f343fc00c003c03f3031
noncomputable def c5721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffc3f300c3c330fc0ff
noncomputable def c5721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5721tl c5721tr
noncomputable def c5721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5721t⟩
theorem c5721tl_closed : every (GhostNGram.checkLocal c5721M c5721S 1) c5721tl.values = true := by
  decide +kernel
theorem c5721tr_closed : every (GhostNGram.checkLocal c5721M c5721S 1) c5721tr.values = true := by
  decide +kernel
theorem c5721t_closed : every (GhostNGram.checkLocal c5721M c5721S 1) c5721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5721tl c5721tr (by decide +kernel) c5721tl_closed c5721tr_closed
noncomputable def c5721 : VerifiedNonhalting4 := ⟨c5721M,
  GhostNGram.check_neverHalts c5721M c5721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5721t_closed)⟩
noncomputable def c5722M : Machine 4 := unpackMachine4 24469471217
noncomputable def c5722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0c0ce0f38cff00383cd0fc80f100c0330033430e
noncomputable def c5722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c5722t⟩
theorem c5722t_closed : every (GhostNGram.checkLocal c5722M c5722S 1) c5722t.values = true := by
  decide +kernel
noncomputable def c5722 : VerifiedNonhalting4 := ⟨c5722M,
  GhostNGram.check_neverHalts c5722M c5722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5722t_closed)⟩
noncomputable def c5723M : Machine 4 := unpackMachine4 24501471217
noncomputable def c5723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0ff803e03f83c30f343f103343f000c00f003c43f2
noncomputable def c5723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5723t⟩
theorem c5723t_closed : every (GhostNGram.checkLocal c5723M c5723S 1) c5723t.values = true := by
  decide +kernel
noncomputable def c5723 : VerifiedNonhalting4 := ⟨c5723M,
  GhostNGram.check_neverHalts c5723M c5723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5723t_closed)⟩
noncomputable def c5724M : Machine 4 := unpackMachine4 24450335237
noncomputable def c5724tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3303cc3033030cccc330c00c00330000c000c30030c003300cc
noncomputable def c5724tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff703fd003c700f1303c4cfcc0ff300fcc0cf3333ccc3f333fcc
noncomputable def c5724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c5724tll c5724tlr
noncomputable def c5724trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f0c3fc3ccfc80fc3c3f0f03f230fc8cffd03ff70ffd00fc833f2
noncomputable def c5724trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fff33ffc33ffccffc0fff00fff03ff0c3ff30ff3c3fcc3ff
noncomputable def c5724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212931) c5724trl c5724trr
noncomputable def c5724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c5724tl c5724tr
noncomputable def c5724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c5724t⟩
theorem c5724tll_closed : every (GhostNGram.checkLocal c5724M c5724S 2) c5724tll.values = true := by
  decide +kernel
theorem c5724tlr_closed : every (GhostNGram.checkLocal c5724M c5724S 2) c5724tlr.values = true := by
  decide +kernel
theorem c5724tl_closed : every (GhostNGram.checkLocal c5724M c5724S 2) c5724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c5724tll c5724tlr (by decide +kernel) c5724tll_closed c5724tlr_closed
theorem c5724trl_closed : every (GhostNGram.checkLocal c5724M c5724S 2) c5724trl.values = true := by
  decide +kernel
theorem c5724trr_closed : every (GhostNGram.checkLocal c5724M c5724S 2) c5724trr.values = true := by
  decide +kernel
theorem c5724tr_closed : every (GhostNGram.checkLocal c5724M c5724S 2) c5724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212931) c5724trl c5724trr (by decide +kernel) c5724trl_closed c5724trr_closed
theorem c5724t_closed : every (GhostNGram.checkLocal c5724M c5724S 2) c5724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c5724tl c5724tr (by decide +kernel) c5724tl_closed c5724tr_closed
noncomputable def c5724 : VerifiedNonhalting4 := ⟨c5724M,
  GhostNGram.check_neverHalts c5724M c5724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5724t_closed)⟩
noncomputable def c5725M : Machine 4 := unpackMachine4 24549447237
noncomputable def c5725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2c3c4cf13f303cccf300f1c330c0c033000c00c3030c030ccc
noncomputable def c5725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ffcf0f3fe0f0f0fe3fc80fe0ff8fc3
noncomputable def c5725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5725tl c5725tr
noncomputable def c5725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c5725t⟩
theorem c5725tl_closed : every (GhostNGram.checkLocal c5725M c5725S 1) c5725tl.values = true := by
  decide +kernel
theorem c5725tr_closed : every (GhostNGram.checkLocal c5725M c5725S 1) c5725tr.values = true := by
  decide +kernel
theorem c5725t_closed : every (GhostNGram.checkLocal c5725M c5725S 1) c5725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5725tl c5725tr (by decide +kernel) c5725tl_closed c5725tr_closed
noncomputable def c5725 : VerifiedNonhalting4 := ⟨c5725M,
  GhostNGram.check_neverHalts c5725M c5725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5725t_closed)⟩
noncomputable def c5726M : Machine 4 := unpackMachine4 24549447337
noncomputable def c5726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0ff83f203f83c33f30f0c3330c0c00c000c0c300f1
noncomputable def c5726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c5726t⟩
theorem c5726t_closed : every (GhostNGram.checkLocal c5726M c5726S 1) c5726t.values = true := by
  decide +kernel
noncomputable def c5726 : VerifiedNonhalting4 := ⟨c5726M,
  GhostNGram.check_neverHalts c5726M c5726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5726t_closed)⟩
noncomputable def c5727M : Machine 4 := unpackMachine4 24549447497
noncomputable def c5727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f83feffcb3f23fc80fec0c80f1c3c4cfc00c0c3c3ff03f2
noncomputable def c5727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffcfc3ff0c3c3300fc03cf0fc3f
noncomputable def c5727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c5727tl c5727tr
noncomputable def c5727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5727t⟩
theorem c5727tl_closed : every (GhostNGram.checkLocal c5727M c5727S 1) c5727tl.values = true := by
  decide +kernel
theorem c5727tr_closed : every (GhostNGram.checkLocal c5727M c5727S 1) c5727tr.values = true := by
  decide +kernel
theorem c5727t_closed : every (GhostNGram.checkLocal c5727M c5727S 1) c5727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c5727tl c5727tr (by decide +kernel) c5727tl_closed c5727tr_closed
noncomputable def c5727 : VerifiedNonhalting4 := ⟨c5727M,
  GhostNGram.check_neverHalts c5727M c5727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5727t_closed)⟩
noncomputable def c5728M : Machine 4 := unpackMachine4 24549447537
noncomputable def c5728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3fe0fc80fe0f0c0f10ff0ffc03f00300fc0c3c33f03f1
noncomputable def c5728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5728t⟩
theorem c5728t_closed : every (GhostNGram.checkLocal c5728M c5728S 1) c5728t.values = true := by
  decide +kernel
noncomputable def c5728 : VerifiedNonhalting4 := ⟨c5728M,
  GhostNGram.check_neverHalts c5728M c5728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5728t_closed)⟩
noncomputable def c5729M : Machine 4 := unpackMachine4 24549447577
noncomputable def c5729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0ff83c333fc0f10fc8cfc00c0c3c3ff00fe
noncomputable def c5729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5729t⟩
theorem c5729t_closed : every (GhostNGram.checkLocal c5729M c5729S 1) c5729t.values = true := by
  decide +kernel
noncomputable def c5729 : VerifiedNonhalting4 := ⟨c5729M,
  GhostNGram.check_neverHalts c5729M c5729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5729t_closed)⟩
noncomputable def c5730M : Machine 4 := unpackMachine4 24549447597
noncomputable def c5730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0ff83c333fc0f10fc8cfc00c0c3c3ff00fe
noncomputable def c5730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5730t⟩
theorem c5730t_closed : every (GhostNGram.checkLocal c5730M c5730S 1) c5730t.values = true := by
  decide +kernel
noncomputable def c5730 : VerifiedNonhalting4 := ⟨c5730M,
  GhostNGram.check_neverHalts c5730M c5730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5730t_closed)⟩
noncomputable def c5731M : Machine 4 := unpackMachine4 25026247237
noncomputable def c5731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c4fcc0f333ccff330cc333300c00c000c0333ccc
noncomputable def c5731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff3f33fcfff2cfc8ff20fcfff3
noncomputable def c5731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5731tl c5731tr
noncomputable def c5731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5731t⟩
theorem c5731tl_closed : every (GhostNGram.checkLocal c5731M c5731S 1) c5731tl.values = true := by
  decide +kernel
theorem c5731tr_closed : every (GhostNGram.checkLocal c5731M c5731S 1) c5731tr.values = true := by
  decide +kernel
theorem c5731t_closed : every (GhostNGram.checkLocal c5731M c5731S 1) c5731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5731tl c5731tr (by decide +kernel) c5731tl_closed c5731tr_closed
noncomputable def c5731 : VerifiedNonhalting4 := ⟨c5731M,
  GhostNGram.check_neverHalts c5731M c5731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5731t_closed)⟩
noncomputable def c5732M : Machine 4 := unpackMachine4 25026255257
noncomputable def c5732tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310f30fccff30ccc00c000c0333ccc
noncomputable def c5732tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c83cdcf340cdc3c400dc0370cd
noncomputable def c5732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5732tll c5732tlr
noncomputable def c5732trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfff20fcb3f23fc83f3
noncomputable def c5732trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c5732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c5732trl c5732trr
noncomputable def c5732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c5732tl c5732tr
noncomputable def c5732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5732t⟩
theorem c5732tll_closed : every (GhostNGram.checkLocal c5732M c5732S 1) c5732tll.values = true := by
  decide +kernel
theorem c5732tlr_closed : every (GhostNGram.checkLocal c5732M c5732S 1) c5732tlr.values = true := by
  decide +kernel
theorem c5732tl_closed : every (GhostNGram.checkLocal c5732M c5732S 1) c5732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5732tll c5732tlr (by decide +kernel) c5732tll_closed c5732tlr_closed
theorem c5732trl_closed : every (GhostNGram.checkLocal c5732M c5732S 1) c5732trl.values = true := by
  decide +kernel
theorem c5732trr_closed : every (GhostNGram.checkLocal c5732M c5732S 1) c5732trr.values = true := by
  decide +kernel
theorem c5732tr_closed : every (GhostNGram.checkLocal c5732M c5732S 1) c5732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c5732trl c5732trr (by decide +kernel) c5732trl_closed c5732trr_closed
theorem c5732t_closed : every (GhostNGram.checkLocal c5732M c5732S 1) c5732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c5732tl c5732tr (by decide +kernel) c5732tl_closed c5732tr_closed
noncomputable def c5732 : VerifiedNonhalting4 := ⟨c5732M,
  GhostNGram.check_neverHalts c5732M c5732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5732t_closed)⟩
noncomputable def c5733M : Machine 4 := unpackMachine4 25026295257
noncomputable def c5733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034fcc03c4f3000c0c300cc0ccc
noncomputable def c5733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f203370cdcf343f3
noncomputable def c5733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c5733tl c5733tr
noncomputable def c5733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5733t⟩
theorem c5733tl_closed : every (GhostNGram.checkLocal c5733M c5733S 1) c5733tl.values = true := by
  decide +kernel
theorem c5733tr_closed : every (GhostNGram.checkLocal c5733M c5733S 1) c5733tr.values = true := by
  decide +kernel
theorem c5733t_closed : every (GhostNGram.checkLocal c5733M c5733S 1) c5733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c5733tl c5733tr (by decide +kernel) c5733tl_closed c5733tr_closed
noncomputable def c5733 : VerifiedNonhalting4 := ⟨c5733M,
  GhostNGram.check_neverHalts c5733M c5733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5733t_closed)⟩
noncomputable def c5734M : Machine 4 := unpackMachine4 25026311257
noncomputable def c5734tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3281026c000f0f5b1500002814b633aced522d8ceb3b546c6c0000a052d881f3b548b6207ced522d88000b3c000000006012d8800050c001201bed30004ceb3b54
noncomputable def c5734tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4b6207e1b6a2d881f86da4b620015b6a2d880056da001201e1b6800000653824b620015aa809b5675c4d026cf9d7135b1b3e75c4d6c6d59d71362d880056aa
noncomputable def c5734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1862673693773) c5734tll c5734tlr
noncomputable def c5734trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12d8be759b78b62f9d66de2d8800f9b700013acea9d2d8800f9b70012f9d66ddb168000797000e000de5c0000df34834b633ae1b6a2d8ceb86da000159d520c000006f99f
noncomputable def c5734trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x25b59d638db16d6758e36c5a003e38c096be758e36c5af9d638c096ceb3ac76c5b3aceb1c09681f3ac74b6359d66de2d8d6759b76c5a07ceb1c09680038e3
noncomputable def c5734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298618807) c5734trl c5734trr
noncomputable def c5734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1290503898) c5734tl c5734tr
noncomputable def c5734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xaceaf9d675981f300de003c0018000), (unpackWindows 6 3 5 0x22d8a5b16c5a04b40048000), c5734t⟩
theorem c5734tll_closed : every (GhostNGram.checkLocal c5734M c5734S 2) c5734tll.values = true := by
  decide +kernel
theorem c5734tlr_closed : every (GhostNGram.checkLocal c5734M c5734S 2) c5734tlr.values = true := by
  decide +kernel
theorem c5734tl_closed : every (GhostNGram.checkLocal c5734M c5734S 2) c5734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1862673693773) c5734tll c5734tlr (by decide +kernel) c5734tll_closed c5734tlr_closed
theorem c5734trl_closed : every (GhostNGram.checkLocal c5734M c5734S 2) c5734trl.values = true := by
  decide +kernel
theorem c5734trr_closed : every (GhostNGram.checkLocal c5734M c5734S 2) c5734trr.values = true := by
  decide +kernel
theorem c5734tr_closed : every (GhostNGram.checkLocal c5734M c5734S 2) c5734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298618807) c5734trl c5734trr (by decide +kernel) c5734trl_closed c5734trr_closed
theorem c5734t_closed : every (GhostNGram.checkLocal c5734M c5734S 2) c5734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1290503898) c5734tl c5734tr (by decide +kernel) c5734tl_closed c5734tr_closed
noncomputable def c5734 : VerifiedNonhalting4 := ⟨c5734M,
  GhostNGram.check_neverHalts c5734M c5734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5734t_closed)⟩
noncomputable def c5735M : Machine 4 := unpackMachine4 25026375257
noncomputable def c5735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4fcc03c4ff000c0cf00fc0ccc
noncomputable def c5735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f2c3f43fdcff43f3
noncomputable def c5735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c5735tl c5735tr
noncomputable def c5735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5735t⟩
theorem c5735tl_closed : every (GhostNGram.checkLocal c5735M c5735S 1) c5735tl.values = true := by
  decide +kernel
theorem c5735tr_closed : every (GhostNGram.checkLocal c5735M c5735S 1) c5735tr.values = true := by
  decide +kernel
theorem c5735t_closed : every (GhostNGram.checkLocal c5735M c5735S 1) c5735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c5735tl c5735tr (by decide +kernel) c5735tl_closed c5735tr_closed
noncomputable def c5735 : VerifiedNonhalting4 := ⟨c5735M,
  GhostNGram.check_neverHalts c5735M c5735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5735t_closed)⟩
noncomputable def c5736M : Machine 4 := unpackMachine4 25048647277
noncomputable def c5736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0380f103c83f230c433100c0ccc3f30f31
noncomputable def c5736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0fccc3f033b0cecf38f3f
noncomputable def c5736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c5736tl c5736tr
noncomputable def c5736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5736t⟩
theorem c5736tl_closed : every (GhostNGram.checkLocal c5736M c5736S 1) c5736tl.values = true := by
  decide +kernel
theorem c5736tr_closed : every (GhostNGram.checkLocal c5736M c5736S 1) c5736tr.values = true := by
  decide +kernel
theorem c5736t_closed : every (GhostNGram.checkLocal c5736M c5736S 1) c5736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c5736tl c5736tr (by decide +kernel) c5736tl_closed c5736tr_closed
noncomputable def c5736 : VerifiedNonhalting4 := ⟨c5736M,
  GhostNGram.check_neverHalts c5736M c5736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5736t_closed)⟩
noncomputable def c5737M : Machine 4 := unpackMachine4 25080647277
noncomputable def c5737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fff3fec3f83fe0fcc3f20fc4ff103c40303330fcc33c703e
noncomputable def c5737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5737t⟩
theorem c5737t_closed : every (GhostNGram.checkLocal c5737M c5737S 1) c5737t.values = true := by
  decide +kernel
noncomputable def c5737 : VerifiedNonhalting4 := ⟨c5737M,
  GhostNGram.check_neverHalts c5737M c5737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5737t_closed)⟩
noncomputable def c5738M : Machine 4 := unpackMachine4 25083847277
noncomputable def c5738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f83f23fc80f100c0ccc3f30cf2
noncomputable def c5738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccffcff83f3f0ffcff
noncomputable def c5738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c5738tl c5738tr
noncomputable def c5738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5738t⟩
theorem c5738tl_closed : every (GhostNGram.checkLocal c5738M c5738S 1) c5738tl.values = true := by
  decide +kernel
theorem c5738tr_closed : every (GhostNGram.checkLocal c5738M c5738S 1) c5738tr.values = true := by
  decide +kernel
theorem c5738t_closed : every (GhostNGram.checkLocal c5738M c5738S 1) c5738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c5738tl c5738tr (by decide +kernel) c5738tl_closed c5738tr_closed
noncomputable def c5738 : VerifiedNonhalting4 := ⟨c5738M,
  GhostNGram.check_neverHalts c5738M c5738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5738t_closed)⟩
noncomputable def c5739M : Machine 4 := unpackMachine4 25026295297
noncomputable def c5739tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aaae9fa7a8aaaa01e9ea138a807a7a88f2a01e9ea000069fa18000000000602aa480001808f120000602aaa800050c
noncomputable def c5739tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23cae9fa53c8f2a01e94f2aaae9fa53c4e2ba7e94f2aaa807a53c8f2ba7e9ea13188000e344c63a7eb8d138a807a53c
noncomputable def c5739tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1342959495080) c5739tlll c5739tllr
noncomputable def c5739tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3f432810262000f9f0098bf43e7c0000000ca05318807a7f0001201cf970004e873e5c0013a7e9f81318e9fa7f0
noncomputable def c5739tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc5543d3f554098bf4fd4555543d3f5540003f4fd25c554000f4979550003d258c78000f4940988f4fd45
noncomputable def c5739tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465926040869) c5739tlrl c5739tlrr
noncomputable def c5739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319087172) c5739tll c5739tlr
noncomputable def c5739trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x68653820270fd3f55631e3f4fd5500000194e0b1553f4fd5502703d3f55631e0f4fd555554fd3f5579553f4fd55
noncomputable def c5739trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a1cee7c003bf43997000001cee7d31e69fa68f8c78000120c0000e774834c780001a3c0038003997
noncomputable def c5739trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465926026371) c5739trll c5739trlr
noncomputable def c5739trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x231e0f4faebc5543d3ebaf9550f4faeb02703d3ebaf9550003aeb0278fd0ff3d5550003aebc554000ebad5550f4faeb
noncomputable def c5739trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13a1fe3cc098bf4d8f3001201fe3ce31e3f4faebc554fd3ebaf9553f4faeb0270fd3ebac098800d8f3
noncomputable def c5739trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465992411883) c5739trrl c5739trrr
noncomputable def c5739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42412818383) c5739trl c5739trr
noncomputable def c5739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3939843243349) c5739tl c5739tr
noncomputable def c5739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x69fa00f5a1cc039bf4f1e9efd0c0018000), (unpackWindows 12 3 5 0x8c7804e23caa715aaaa98c4098f2aac554aaa80048000), c5739t⟩
theorem c5739tlll_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739tlll.values = true := by
  decide +kernel
theorem c5739tllr_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739tllr.values = true := by
  decide +kernel
theorem c5739tll_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1342959495080) c5739tlll c5739tllr (by decide +kernel) c5739tlll_closed c5739tllr_closed
theorem c5739tlrl_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739tlrl.values = true := by
  decide +kernel
theorem c5739tlrr_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739tlrr.values = true := by
  decide +kernel
theorem c5739tlr_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465926040869) c5739tlrl c5739tlrr (by decide +kernel) c5739tlrl_closed c5739tlrr_closed
theorem c5739tl_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319087172) c5739tll c5739tlr (by decide +kernel) c5739tll_closed c5739tlr_closed
theorem c5739trll_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739trll.values = true := by
  decide +kernel
theorem c5739trlr_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739trlr.values = true := by
  decide +kernel
theorem c5739trl_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465926026371) c5739trll c5739trlr (by decide +kernel) c5739trll_closed c5739trlr_closed
theorem c5739trrl_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739trrl.values = true := by
  decide +kernel
theorem c5739trrr_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739trrr.values = true := by
  decide +kernel
theorem c5739trr_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465992411883) c5739trrl c5739trrr (by decide +kernel) c5739trrl_closed c5739trrr_closed
theorem c5739tr_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42412818383) c5739trl c5739trr (by decide +kernel) c5739trl_closed c5739trr_closed
theorem c5739t_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3939843243349) c5739tl c5739tr (by decide +kernel) c5739tl_closed c5739tr_closed
noncomputable def c5739 : VerifiedNonhalting4 := ⟨c5739M,
  GhostNGram.check_neverHalts c5739M c5739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5739t_closed)⟩
noncomputable def c5740M : Machine 4 := unpackMachine4 25026311297
noncomputable def c5740tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff30ccc00c0c30f033ccc
noncomputable def c5740tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbf320fcb33203370cd0cc8f32
noncomputable def c5740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c5740tll c5740tlr
noncomputable def c5740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffff3cfccff3f3cfff2c0cccf30fcf03f
noncomputable def c5740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5740tl c5740tr
noncomputable def c5740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5740t⟩
theorem c5740tll_closed : every (GhostNGram.checkLocal c5740M c5740S 1) c5740tll.values = true := by
  decide +kernel
theorem c5740tlr_closed : every (GhostNGram.checkLocal c5740M c5740S 1) c5740tlr.values = true := by
  decide +kernel
theorem c5740tl_closed : every (GhostNGram.checkLocal c5740M c5740S 1) c5740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c5740tll c5740tlr (by decide +kernel) c5740tll_closed c5740tlr_closed
theorem c5740tr_closed : every (GhostNGram.checkLocal c5740M c5740S 1) c5740tr.values = true := by
  decide +kernel
theorem c5740t_closed : every (GhostNGram.checkLocal c5740M c5740S 1) c5740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5740tl c5740tr (by decide +kernel) c5740tl_closed c5740tr_closed
noncomputable def c5740 : VerifiedNonhalting4 := ⟨c5740M,
  GhostNGram.check_neverHalts c5740M c5740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5740t_closed)⟩
noncomputable def c5741M : Machine 4 := unpackMachine4 25026375297
noncomputable def c5741tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf33f0cc0cf30f3ccfcfc3f00c000c330303cfc0f0cc
noncomputable def c5741tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f20fff4fffdffff400f10ff30ffccfff33c0fd
noncomputable def c5741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c5741tll c5741tlr
noncomputable def c5741trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff303fcc3ff33ffccf3f33c3cff0f30cfcff3f3
noncomputable def c5741trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffff0ffc0fff33ffc03ff303ffc0ff0c3fcc3ff
noncomputable def c5741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c5741trl c5741trr
noncomputable def c5741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c5741tl c5741tr
noncomputable def c5741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c5741t⟩
theorem c5741tll_closed : every (GhostNGram.checkLocal c5741M c5741S 2) c5741tll.values = true := by
  decide +kernel
theorem c5741tlr_closed : every (GhostNGram.checkLocal c5741M c5741S 2) c5741tlr.values = true := by
  decide +kernel
theorem c5741tl_closed : every (GhostNGram.checkLocal c5741M c5741S 2) c5741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c5741tll c5741tlr (by decide +kernel) c5741tll_closed c5741tlr_closed
theorem c5741trl_closed : every (GhostNGram.checkLocal c5741M c5741S 2) c5741trl.values = true := by
  decide +kernel
theorem c5741trr_closed : every (GhostNGram.checkLocal c5741M c5741S 2) c5741trr.values = true := by
  decide +kernel
theorem c5741tr_closed : every (GhostNGram.checkLocal c5741M c5741S 2) c5741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c5741trl c5741trr (by decide +kernel) c5741trl_closed c5741trr_closed
theorem c5741t_closed : every (GhostNGram.checkLocal c5741M c5741S 2) c5741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c5741tl c5741tr (by decide +kernel) c5741tl_closed c5741tr_closed
noncomputable def c5741 : VerifiedNonhalting4 := ⟨c5741M,
  GhostNGram.check_neverHalts c5741M c5741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5741t_closed)⟩
noncomputable def c5742M : Machine 4 := unpackMachine4 25026391297
noncomputable def c5742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2cfc8ff2c3f70f103f43f2ff33ccc3f33c0c00c0c3033300f1
noncomputable def c5742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ffc0fcff3ffcc3f333cfcf3cfcf0ff
noncomputable def c5742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c5742tl c5742tr
noncomputable def c5742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5742t⟩
theorem c5742tl_closed : every (GhostNGram.checkLocal c5742M c5742S 1) c5742tl.values = true := by
  decide +kernel
theorem c5742tr_closed : every (GhostNGram.checkLocal c5742M c5742S 1) c5742tr.values = true := by
  decide +kernel
theorem c5742t_closed : every (GhostNGram.checkLocal c5742M c5742S 1) c5742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c5742tl c5742tr (by decide +kernel) c5742tl_closed c5742tr_closed
noncomputable def c5742 : VerifiedNonhalting4 := ⟨c5742M,
  GhostNGram.check_neverHalts c5742M c5742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5742t_closed)⟩
noncomputable def c5743M : Machine 4 := unpackMachine4 25026271357
noncomputable def c5743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fc30d03c8fcc00c0ccc03c43f2
noncomputable def c5743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5743t⟩
theorem c5743t_closed : every (GhostNGram.checkLocal c5743M c5743S 1) c5743t.values = true := by
  decide +kernel
noncomputable def c5743 : VerifiedNonhalting4 := ⟨c5743M,
  GhostNGram.check_neverHalts c5743M c5743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5743t_closed)⟩
noncomputable def c5744M : Machine 4 := unpackMachine4 25026351357
noncomputable def c5744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff0fc833d33c8fcc00c0ccc03c4ff2
noncomputable def c5744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5744t⟩
theorem c5744t_closed : every (GhostNGram.checkLocal c5744M c5744S 1) c5744t.values = true := by
  decide +kernel
noncomputable def c5744 : VerifiedNonhalting4 := ⟨c5744M,
  GhostNGram.check_neverHalts c5744M c5744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5744t_closed)⟩
noncomputable def c5745M : Machine 4 := unpackMachine4 25035847377
noncomputable def c5745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fc0f20fc8fcc00c0ccc03c430e
noncomputable def c5745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5745t⟩
theorem c5745t_closed : every (GhostNGram.checkLocal c5745M c5745S 1) c5745t.values = true := by
  decide +kernel
noncomputable def c5745 : VerifiedNonhalting4 := ⟨c5745M,
  GhostNGram.check_neverHalts c5745M c5745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5745t_closed)⟩
noncomputable def c5746M : Machine 4 := unpackMachine4 25067847377
noncomputable def c5746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff3fc8cf20fc8fcc00c0ccc03c433e
noncomputable def c5746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5746t⟩
theorem c5746t_closed : every (GhostNGram.checkLocal c5746M c5746S 1) c5746t.values = true := by
  decide +kernel
noncomputable def c5746 : VerifiedNonhalting4 := ⟨c5746M,
  GhostNGram.check_neverHalts c5746M c5746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5746t_closed)⟩
noncomputable def c5747M : Machine 4 := unpackMachine4 25026295437
noncomputable def c5747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c5747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3f3ff343f233ffccd0f340f13ff3ffc3334fcd
noncomputable def c5747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c5747tl c5747tr
noncomputable def c5747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5747t⟩
theorem c5747tl_closed : every (GhostNGram.checkLocal c5747M c5747S 1) c5747tl.values = true := by
  decide +kernel
theorem c5747tr_closed : every (GhostNGram.checkLocal c5747M c5747S 1) c5747tr.values = true := by
  decide +kernel
theorem c5747t_closed : every (GhostNGram.checkLocal c5747M c5747S 1) c5747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c5747tl c5747tr (by decide +kernel) c5747tl_closed c5747tr_closed
noncomputable def c5747 : VerifiedNonhalting4 := ⟨c5747M,
  GhostNGram.check_neverHalts c5747M c5747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5747t_closed)⟩
noncomputable def c5748M : Machine 4 := unpackMachine4 25026303437
noncomputable def c5748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03400d30340313ff3ffc03c4cfcf0f3f3cf3c0030f0c3f30ffc3cfc
noncomputable def c5748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3cfc3f330fc0ff03c8fcdff34ccd3c37f0df3343f2
noncomputable def c5748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c5748tl c5748tr
noncomputable def c5748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5748t⟩
theorem c5748tl_closed : every (GhostNGram.checkLocal c5748M c5748S 1) c5748tl.values = true := by
  decide +kernel
theorem c5748tr_closed : every (GhostNGram.checkLocal c5748M c5748S 1) c5748tr.values = true := by
  decide +kernel
theorem c5748t_closed : every (GhostNGram.checkLocal c5748M c5748S 1) c5748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c5748tl c5748tr (by decide +kernel) c5748tl_closed c5748tr_closed
noncomputable def c5748 : VerifiedNonhalting4 := ⟨c5748M,
  GhostNGram.check_neverHalts c5748M c5748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5748t_closed)⟩
noncomputable def c5749M : Machine 4 := unpackMachine4 25026375437
noncomputable def c5749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f233f7cfd0fcfffc0ff0ffc33f0030f0c3c3cf3f00f1
noncomputable def c5749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5749t⟩
theorem c5749t_closed : every (GhostNGram.checkLocal c5749M c5749S 1) c5749t.values = true := by
  decide +kernel
noncomputable def c5749 : VerifiedNonhalting4 := ⟨c5749M,
  GhostNGram.check_neverHalts c5749M c5749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5749t_closed)⟩
noncomputable def c5750M : Machine 4 := unpackMachine4 25026383437
noncomputable def c5750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c5750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0fffffdf3f43fd3ff43f2
noncomputable def c5750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5750tl c5750tr
noncomputable def c5750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5750t⟩
theorem c5750tl_closed : every (GhostNGram.checkLocal c5750M c5750S 1) c5750tl.values = true := by
  decide +kernel
theorem c5750tr_closed : every (GhostNGram.checkLocal c5750M c5750S 1) c5750tr.values = true := by
  decide +kernel
theorem c5750t_closed : every (GhostNGram.checkLocal c5750M c5750S 1) c5750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5750tl c5750tr (by decide +kernel) c5750tl_closed c5750tr_closed
noncomputable def c5750 : VerifiedNonhalting4 := ⟨c5750M,
  GhostNGram.check_neverHalts c5750M c5750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5750t_closed)⟩
noncomputable def c5751M : Machine 4 := unpackMachine4 25026263457
noncomputable def c5751tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3703103c70f13ff3ffc00c0cfcf3f0031
noncomputable def c5751tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2cf37fcd03cbccdf0340cdc3343cd
noncomputable def c5751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c5751tll c5751tlr
noncomputable def c5751trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccff2f3c83f2cfcbff2
noncomputable def c5751trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c5751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c5751trl c5751trr
noncomputable def c5751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c5751tl c5751tr
noncomputable def c5751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5751t⟩
theorem c5751tll_closed : every (GhostNGram.checkLocal c5751M c5751S 1) c5751tll.values = true := by
  decide +kernel
theorem c5751tlr_closed : every (GhostNGram.checkLocal c5751M c5751S 1) c5751tlr.values = true := by
  decide +kernel
theorem c5751tl_closed : every (GhostNGram.checkLocal c5751M c5751S 1) c5751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c5751tll c5751tlr (by decide +kernel) c5751tll_closed c5751tlr_closed
theorem c5751trl_closed : every (GhostNGram.checkLocal c5751M c5751S 1) c5751trl.values = true := by
  decide +kernel
theorem c5751trr_closed : every (GhostNGram.checkLocal c5751M c5751S 1) c5751trr.values = true := by
  decide +kernel
theorem c5751tr_closed : every (GhostNGram.checkLocal c5751M c5751S 1) c5751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c5751trl c5751trr (by decide +kernel) c5751trl_closed c5751trr_closed
theorem c5751t_closed : every (GhostNGram.checkLocal c5751M c5751S 1) c5751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c5751tl c5751tr (by decide +kernel) c5751tl_closed c5751tr_closed
noncomputable def c5751 : VerifiedNonhalting4 := ⟨c5751M,
  GhostNGram.check_neverHalts c5751M c5751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5751t_closed)⟩
noncomputable def c5752M : Machine 4 := unpackMachine4 25026303457
noncomputable def c5752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0d00c40f100c0cfc3ff000d
noncomputable def c5752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0fccc3fff340f20fc8f3f
noncomputable def c5752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5752tl c5752tr
noncomputable def c5752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5752t⟩
theorem c5752tl_closed : every (GhostNGram.checkLocal c5752M c5752S 1) c5752tl.values = true := by
  decide +kernel
theorem c5752tr_closed : every (GhostNGram.checkLocal c5752M c5752S 1) c5752tr.values = true := by
  decide +kernel
theorem c5752t_closed : every (GhostNGram.checkLocal c5752M c5752S 1) c5752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5752tl c5752tr (by decide +kernel) c5752tl_closed c5752tr_closed
noncomputable def c5752 : VerifiedNonhalting4 := ⟨c5752M,
  GhostNGram.check_neverHalts c5752M c5752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5752t_closed)⟩
noncomputable def c5753M : Machine 4 := unpackMachine4 25026319457
noncomputable def c5753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcf3f0fccc3f03fffcdfc37ccd03c403033f0ffcf0343f2
noncomputable def c5753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5753t⟩
theorem c5753t_closed : every (GhostNGram.checkLocal c5753M c5753S 1) c5753t.values = true := by
  decide +kernel
noncomputable def c5753 : VerifiedNonhalting4 := ⟨c5753M,
  GhostNGram.check_neverHalts c5753M c5753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5753t_closed)⟩
noncomputable def c5754M : Machine 4 := unpackMachine4 25026359457
noncomputable def c5754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf0f4cfdf3f4ffc00c3c3033f00f1
noncomputable def c5754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c5754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5754tl c5754tr
noncomputable def c5754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5754t⟩
theorem c5754tl_closed : every (GhostNGram.checkLocal c5754M c5754S 1) c5754tl.values = true := by
  decide +kernel
theorem c5754tr_closed : every (GhostNGram.checkLocal c5754M c5754S 1) c5754tr.values = true := by
  decide +kernel
theorem c5754t_closed : every (GhostNGram.checkLocal c5754M c5754S 1) c5754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5754tl c5754tr (by decide +kernel) c5754tl_closed c5754tr_closed
noncomputable def c5754 : VerifiedNonhalting4 := ⟨c5754M,
  GhostNGram.check_neverHalts c5754M c5754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5754t_closed)⟩
noncomputable def c5755M : Machine 4 := unpackMachine4 25026375457
noncomputable def c5755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fc83f333ffc3df3f4ffc00c0cfc03c7ffd
noncomputable def c5755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5755t⟩
theorem c5755t_closed : every (GhostNGram.checkLocal c5755M c5755S 1) c5755t.values = true := by
  decide +kernel
noncomputable def c5755 : VerifiedNonhalting4 := ⟨c5755M,
  GhostNGram.check_neverHalts c5755M c5755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5755t_closed)⟩
noncomputable def c5756M : Machine 4 := unpackMachine4 25026383457
noncomputable def c5756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f23ff7ffd0fcfcfdf0f4cfd03c403033f0ffc0fc43fd
noncomputable def c5756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5756t⟩
theorem c5756t_closed : every (GhostNGram.checkLocal c5756M c5756S 1) c5756t.values = true := by
  decide +kernel
noncomputable def c5756 : VerifiedNonhalting4 := ⟨c5756M,
  GhostNGram.check_neverHalts c5756M c5756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5756t_closed)⟩
noncomputable def c5757M : Machine 4 := unpackMachine4 25026399457
noncomputable def c5757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fc83f333ffc3df3f4ffc00c0cfc03c7ffd
noncomputable def c5757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5757t⟩
theorem c5757t_closed : every (GhostNGram.checkLocal c5757M c5757S 1) c5757t.values = true := by
  decide +kernel
noncomputable def c5757 : VerifiedNonhalting4 := ⟨c5757M,
  GhostNGram.check_neverHalts c5757M c5757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5757t_closed)⟩
noncomputable def c5758M : Machine 4 := unpackMachine4 25045447477
noncomputable def c5758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ce3ff38fff200fc8f3f23c3383ffc003c43f3c000c0333c0cff0f0f2
noncomputable def c5758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0fffc0fc30fffc3fcf3ff
noncomputable def c5758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c5758tl c5758tr
noncomputable def c5758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c5758t⟩
theorem c5758tl_closed : every (GhostNGram.checkLocal c5758M c5758S 2) c5758tl.values = true := by
  decide +kernel
theorem c5758tr_closed : every (GhostNGram.checkLocal c5758M c5758S 2) c5758tr.values = true := by
  decide +kernel
theorem c5758t_closed : every (GhostNGram.checkLocal c5758M c5758S 2) c5758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c5758tl c5758tr (by decide +kernel) c5758tl_closed c5758tr_closed
noncomputable def c5758 : VerifiedNonhalting4 := ⟨c5758M,
  GhostNGram.check_neverHalts c5758M c5758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5758t_closed)⟩
noncomputable def c5759M : Machine 4 := unpackMachine4 25055047477
noncomputable def c5759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcf3f0fccc3f03ffccef03bf0e03c403033f0ffc0fcbfce
noncomputable def c5759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5759t⟩
theorem c5759t_closed : every (GhostNGram.checkLocal c5759M c5759S 1) c5759t.values = true := by
  decide +kernel
noncomputable def c5759 : VerifiedNonhalting4 := ⟨c5759M,
  GhostNGram.check_neverHalts c5759M c5759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5759t_closed)⟩
noncomputable def c5760M : Machine 4 := unpackMachine4 25071047477
noncomputable def c5760tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fcf3fe3fff80ff3003c403f2000c033fc0fff0f0fe
noncomputable def c5760tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff3c3fff0ff00ffff3ff
noncomputable def c5760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c5760tl c5760tr
noncomputable def c5760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c5760t⟩
theorem c5760tl_closed : every (GhostNGram.checkLocal c5760M c5760S 2) c5760tl.values = true := by
  decide +kernel
theorem c5760tr_closed : every (GhostNGram.checkLocal c5760M c5760S 2) c5760tr.values = true := by
  decide +kernel
theorem c5760t_closed : every (GhostNGram.checkLocal c5760M c5760S 2) c5760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c5760tl c5760tr (by decide +kernel) c5760tl_closed c5760tr_closed
noncomputable def c5760 : VerifiedNonhalting4 := ⟨c5760M,
  GhostNGram.check_neverHalts c5760M c5760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5760t_closed)⟩
noncomputable def c5761M : Machine 4 := unpackMachine4 25077447477
noncomputable def c5761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcffffff83f333fc3f2f0f8ffc00c0cfc03c7cfe
noncomputable def c5761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5761t⟩
theorem c5761t_closed : every (GhostNGram.checkLocal c5761M c5761S 1) c5761t.values = true := by
  decide +kernel
noncomputable def c5761 : VerifiedNonhalting4 := ⟨c5761M,
  GhostNGram.check_neverHalts c5761M c5761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5761t_closed)⟩
noncomputable def c5762M : Machine 4 := unpackMachine4 25083847477
noncomputable def c5762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fffff83fe3ff83f333f83f2f0f8ffc00c0cfc03c7cfe
noncomputable def c5762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5762t⟩
theorem c5762t_closed : every (GhostNGram.checkLocal c5762M c5762S 1) c5762t.values = true := by
  decide +kernel
noncomputable def c5762 : VerifiedNonhalting4 := ⟨c5762M,
  GhostNGram.check_neverHalts c5762M c5762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5762t_closed)⟩
noncomputable def c5763M : Machine 4 := unpackMachine4 25087047477
noncomputable def c5763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcffffff83f333fc3f2f0f8ffc00c0cfc03c7cfe
noncomputable def c5763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5763t⟩
theorem c5763t_closed : every (GhostNGram.checkLocal c5763M c5763S 1) c5763t.values = true := by
  decide +kernel
noncomputable def c5763 : VerifiedNonhalting4 := ⟨c5763M,
  GhostNGram.check_neverHalts c5763M c5763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5763t_closed)⟩
noncomputable def c5764M : Machine 4 := unpackMachine4 25026247497
noncomputable def c5764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f20fccffc00c0cfc03c7c3f
noncomputable def c5764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5764t⟩
theorem c5764t_closed : every (GhostNGram.checkLocal c5764M c5764S 1) c5764t.values = true := by
  decide +kernel
noncomputable def c5764 : VerifiedNonhalting4 := ⟨c5764M,
  GhostNGram.check_neverHalts c5764M c5764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5764t_closed)⟩
noncomputable def c5765M : Machine 4 := unpackMachine4 25090255237
noncomputable def c5765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff34ccd03c70f1f3370cc0f3300c00c000c03333cc
noncomputable def c5765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff3f33fcfff2cfc8ff20fcfff3
noncomputable def c5765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5765tl c5765tr
noncomputable def c5765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5765t⟩
theorem c5765tl_closed : every (GhostNGram.checkLocal c5765M c5765S 1) c5765tl.values = true := by
  decide +kernel
theorem c5765tr_closed : every (GhostNGram.checkLocal c5765M c5765S 1) c5765tr.values = true := by
  decide +kernel
theorem c5765t_closed : every (GhostNGram.checkLocal c5765M c5765S 1) c5765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5765tl c5765tr (by decide +kernel) c5765tl_closed c5765tr_closed
noncomputable def c5765 : VerifiedNonhalting4 := ⟨c5765M,
  GhostNGram.check_neverHalts c5765M c5765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5765t_closed)⟩
noncomputable def c5766M : Machine 4 := unpackMachine4 25090255257
noncomputable def c5766tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10f333cc00c40cc00c000cc0330cc
noncomputable def c5766tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff37ccd00340cd33343cd
noncomputable def c5766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c5766tll c5766tlr
noncomputable def c5766trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfff20fcb3f23fc83f3
noncomputable def c5766trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c5766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c5766trl c5766trr
noncomputable def c5766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c5766tl c5766tr
noncomputable def c5766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5766t⟩
theorem c5766tll_closed : every (GhostNGram.checkLocal c5766M c5766S 1) c5766tll.values = true := by
  decide +kernel
theorem c5766tlr_closed : every (GhostNGram.checkLocal c5766M c5766S 1) c5766tlr.values = true := by
  decide +kernel
theorem c5766tl_closed : every (GhostNGram.checkLocal c5766M c5766S 1) c5766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c5766tll c5766tlr (by decide +kernel) c5766tll_closed c5766tlr_closed
theorem c5766trl_closed : every (GhostNGram.checkLocal c5766M c5766S 1) c5766trl.values = true := by
  decide +kernel
theorem c5766trr_closed : every (GhostNGram.checkLocal c5766M c5766S 1) c5766trr.values = true := by
  decide +kernel
theorem c5766tr_closed : every (GhostNGram.checkLocal c5766M c5766S 1) c5766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c5766trl c5766trr (by decide +kernel) c5766trl_closed c5766trr_closed
theorem c5766t_closed : every (GhostNGram.checkLocal c5766M c5766S 1) c5766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c5766tl c5766tr (by decide +kernel) c5766tl_closed c5766tr_closed
noncomputable def c5766 : VerifiedNonhalting4 := ⟨c5766M,
  GhostNGram.check_neverHalts c5766M c5766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5766t_closed)⟩
noncomputable def c5767M : Machine 4 := unpackMachine4 25090255337
noncomputable def c5767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc0c3330cc33000c00c0c303cc300c
noncomputable def c5767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f20334ccd3f343f3
noncomputable def c5767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5767tl c5767tr
noncomputable def c5767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5767t⟩
theorem c5767tl_closed : every (GhostNGram.checkLocal c5767M c5767S 1) c5767tl.values = true := by
  decide +kernel
theorem c5767tr_closed : every (GhostNGram.checkLocal c5767M c5767S 1) c5767tr.values = true := by
  decide +kernel
theorem c5767t_closed : every (GhostNGram.checkLocal c5767M c5767S 1) c5767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5767tl c5767tr (by decide +kernel) c5767tl_closed c5767tr_closed
noncomputable def c5767 : VerifiedNonhalting4 := ⟨c5767M,
  GhostNGram.check_neverHalts c5767M c5767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5767t_closed)⟩
noncomputable def c5768M : Machine 4 := unpackMachine4 25090255437
noncomputable def c5768tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f0c3cf0f003c00c0c30f0c303c
noncomputable def c5768tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337ffcf3f33fc3ff00f1
noncomputable def c5768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c5768tll c5768tlr
noncomputable def c5768trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccff2ffc83f2f334fcdff373f2
noncomputable def c5768trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff3fcfff333fc3ff
noncomputable def c5768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c5768trl c5768trr
noncomputable def c5768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5768tl c5768tr
noncomputable def c5768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5768t⟩
theorem c5768tll_closed : every (GhostNGram.checkLocal c5768M c5768S 1) c5768tll.values = true := by
  decide +kernel
theorem c5768tlr_closed : every (GhostNGram.checkLocal c5768M c5768S 1) c5768tlr.values = true := by
  decide +kernel
theorem c5768tl_closed : every (GhostNGram.checkLocal c5768M c5768S 1) c5768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c5768tll c5768tlr (by decide +kernel) c5768tll_closed c5768tlr_closed
theorem c5768trl_closed : every (GhostNGram.checkLocal c5768M c5768S 1) c5768trl.values = true := by
  decide +kernel
theorem c5768trr_closed : every (GhostNGram.checkLocal c5768M c5768S 1) c5768trr.values = true := by
  decide +kernel
theorem c5768tr_closed : every (GhostNGram.checkLocal c5768M c5768S 1) c5768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c5768trl c5768trr (by decide +kernel) c5768trl_closed c5768trr_closed
theorem c5768t_closed : every (GhostNGram.checkLocal c5768M c5768S 1) c5768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5768tl c5768tr (by decide +kernel) c5768tl_closed c5768tr_closed
noncomputable def c5768 : VerifiedNonhalting4 := ⟨c5768M,
  GhostNGram.check_neverHalts c5768M c5768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5768t_closed)⟩
noncomputable def c5769M : Machine 4 := unpackMachine4 25090255537
noncomputable def c5769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff0ff000c0cf00fc303c
noncomputable def c5769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffcfcd0fc4ccd0f343f2
noncomputable def c5769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5769tl c5769tr
noncomputable def c5769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5769t⟩
theorem c5769tl_closed : every (GhostNGram.checkLocal c5769M c5769S 1) c5769tl.values = true := by
  decide +kernel
theorem c5769tr_closed : every (GhostNGram.checkLocal c5769M c5769S 1) c5769tr.values = true := by
  decide +kernel
theorem c5769t_closed : every (GhostNGram.checkLocal c5769M c5769S 1) c5769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5769tl c5769tr (by decide +kernel) c5769tl_closed c5769tr_closed
noncomputable def c5769 : VerifiedNonhalting4 := ⟨c5769M,
  GhostNGram.check_neverHalts c5769M c5769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5769t_closed)⟩
noncomputable def c5770M : Machine 4 := unpackMachine4 25090255577
noncomputable def c5770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8ccd3f373fc00c303cc3f00f1
noncomputable def c5770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3fc83f3f0ffcff
noncomputable def c5770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5770tl c5770tr
noncomputable def c5770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5770t⟩
theorem c5770tl_closed : every (GhostNGram.checkLocal c5770M c5770S 1) c5770tl.values = true := by
  decide +kernel
theorem c5770tr_closed : every (GhostNGram.checkLocal c5770M c5770S 1) c5770tr.values = true := by
  decide +kernel
theorem c5770t_closed : every (GhostNGram.checkLocal c5770M c5770S 1) c5770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5770tl c5770tr (by decide +kernel) c5770tl_closed c5770tr_closed
noncomputable def c5770 : VerifiedNonhalting4 := ⟨c5770M,
  GhostNGram.check_neverHalts c5770M c5770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5770t_closed)⟩
noncomputable def c5771M : Machine 4 := unpackMachine4 25109471217
noncomputable def c5771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe3334fcd0fc80f100c0c303cc00cd
noncomputable def c5771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fff3ce0c3b30ec3383f3
noncomputable def c5771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c5771tl c5771tr
noncomputable def c5771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5771t⟩
theorem c5771tl_closed : every (GhostNGram.checkLocal c5771M c5771S 1) c5771tl.values = true := by
  decide +kernel
theorem c5771tr_closed : every (GhostNGram.checkLocal c5771M c5771S 1) c5771tr.values = true := by
  decide +kernel
theorem c5771t_closed : every (GhostNGram.checkLocal c5771M c5771S 1) c5771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c5771tl c5771tr (by decide +kernel) c5771tl_closed c5771tr_closed
noncomputable def c5771 : VerifiedNonhalting4 := ⟨c5771M,
  GhostNGram.check_neverHalts c5771M c5771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5771t_closed)⟩
noncomputable def c5772M : Machine 4 := unpackMachine4 25141471217
noncomputable def c5772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0fc4ccd0f34ff000c0cf00fc00f1
noncomputable def c5772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffc3fec0f80fec3fb3fe
noncomputable def c5772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5772tl c5772tr
noncomputable def c5772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5772t⟩
theorem c5772tl_closed : every (GhostNGram.checkLocal c5772M c5772S 1) c5772tl.values = true := by
  decide +kernel
theorem c5772tr_closed : every (GhostNGram.checkLocal c5772M c5772S 1) c5772tr.values = true := by
  decide +kernel
theorem c5772t_closed : every (GhostNGram.checkLocal c5772M c5772S 1) c5772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5772tl c5772tr (by decide +kernel) c5772tl_closed c5772tr_closed
noncomputable def c5772 : VerifiedNonhalting4 := ⟨c5772M,
  GhostNGram.check_neverHalts c5772M c5772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5772t_closed)⟩
noncomputable def c5773M : Machine 4 := unpackMachine4 25109479217
noncomputable def c5773tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc34f30dcc037f00d0cc37f330cc0c73330000c033303ccc000f1
noncomputable def c5773tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f230338fccdff33433cdf33343ccd3c3340ccd333373ccd
noncomputable def c5773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c5773tll c5773tlr
noncomputable def c5773trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3ccfcf3333cfccf30f3ccf0f3fc3ccc0f3300cfc033f03cc0cf3
noncomputable def c5773trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff00ffcc33ff0cfcc0fff00fc033f0cfcf33f303fcf033f
noncomputable def c5773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261363) c5773trl c5773trr
noncomputable def c5773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c5773tl c5773tr
noncomputable def c5773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 7 3 2 0x3f3f30fc300), c5773t⟩
theorem c5773tll_closed : every (GhostNGram.checkLocal c5773M c5773S 2) c5773tll.values = true := by
  decide +kernel
theorem c5773tlr_closed : every (GhostNGram.checkLocal c5773M c5773S 2) c5773tlr.values = true := by
  decide +kernel
theorem c5773tl_closed : every (GhostNGram.checkLocal c5773M c5773S 2) c5773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c5773tll c5773tlr (by decide +kernel) c5773tll_closed c5773tlr_closed
theorem c5773trl_closed : every (GhostNGram.checkLocal c5773M c5773S 2) c5773trl.values = true := by
  decide +kernel
theorem c5773trr_closed : every (GhostNGram.checkLocal c5773M c5773S 2) c5773trr.values = true := by
  decide +kernel
theorem c5773tr_closed : every (GhostNGram.checkLocal c5773M c5773S 2) c5773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261363) c5773trl c5773trr (by decide +kernel) c5773trl_closed c5773trr_closed
theorem c5773t_closed : every (GhostNGram.checkLocal c5773M c5773S 2) c5773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c5773tl c5773tr (by decide +kernel) c5773tl_closed c5773tr_closed
noncomputable def c5773 : VerifiedNonhalting4 := ⟨c5773M,
  GhostNGram.check_neverHalts c5773M c5773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5773t_closed)⟩
noncomputable def c5774M : Machine 4 := unpackMachine4 25141479217
noncomputable def c5774tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03fbffcd00fc83fcd3cf37f3cd3ff37f0cdfc034f0cdcc0c400303cfc3f3f0003c433cd
noncomputable def c5774tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0ffc03ff30fffc0fff00fcc0ff0c3fcfff303fcc3ff33cfccf0f3fc3cc33f3fcfcffff3
noncomputable def c5774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c5774tl c5774tr
noncomputable def c5774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c5774t⟩
theorem c5774tl_closed : every (GhostNGram.checkLocal c5774M c5774S 2) c5774tl.values = true := by
  decide +kernel
theorem c5774tr_closed : every (GhostNGram.checkLocal c5774M c5774S 2) c5774tr.values = true := by
  decide +kernel
theorem c5774t_closed : every (GhostNGram.checkLocal c5774M c5774S 2) c5774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c5774tl c5774tr (by decide +kernel) c5774tl_closed c5774tr_closed
noncomputable def c5774 : VerifiedNonhalting4 := ⟨c5774M,
  GhostNGram.check_neverHalts c5774M c5774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5774t_closed)⟩
noncomputable def c5775M : Machine 4 := unpackMachine4 25090295277
noncomputable def c5775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fcfcd03c80f100c030c33343f2
noncomputable def c5775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5775t⟩
theorem c5775t_closed : every (GhostNGram.checkLocal c5775M c5775S 1) c5775t.values = true := by
  decide +kernel
noncomputable def c5775 : VerifiedNonhalting4 := ⟨c5775M,
  GhostNGram.check_neverHalts c5775M c5775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5775t_closed)⟩
noncomputable def c5776M : Machine 4 := unpackMachine4 25090295477
noncomputable def c5776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff0fc8fcd33c80f100c033c3334ff2
noncomputable def c5776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5776t⟩
theorem c5776t_closed : every (GhostNGram.checkLocal c5776M c5776S 1) c5776t.values = true := by
  decide +kernel
noncomputable def c5776 : VerifiedNonhalting4 := ⟨c5776M,
  GhostNGram.check_neverHalts c5776M c5776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5776t_closed)⟩
noncomputable def c5777M : Machine 4 := unpackMachine4 25125511217
noncomputable def c5777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34fcdf034ccdf334ff0ffc0cf000c3c30f3c00f1
noncomputable def c5777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3f33fcccff0cf8f3e0cc83f230f8cf3
noncomputable def c5777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c5777tl c5777tr
noncomputable def c5777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5777t⟩
theorem c5777tl_closed : every (GhostNGram.checkLocal c5777M c5777S 1) c5777tl.values = true := by
  decide +kernel
theorem c5777tr_closed : every (GhostNGram.checkLocal c5777M c5777S 1) c5777tr.values = true := by
  decide +kernel
theorem c5777t_closed : every (GhostNGram.checkLocal c5777M c5777S 1) c5777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c5777tl c5777tr (by decide +kernel) c5777tl_closed c5777tr_closed
noncomputable def c5777 : VerifiedNonhalting4 := ⟨c5777M,
  GhostNGram.check_neverHalts c5777M c5777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5777t_closed)⟩
noncomputable def c5778M : Machine 4 := unpackMachine4 25090335237
noncomputable def c5778tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303ccf0f33f0ccf0330f0cc00f33c00c00330000c000c30030c003300cc
noncomputable def c5778tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fd0fff433fdc03c7c0f1ccff4ffccfff330fccfcf300fccf3f3000f1
noncomputable def c5778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c5778tll c5778tlr
noncomputable def c5778trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3fcfff3c3fcfcff3fffccf3f2fcfcb03f2ffff403f2f0fc80ff3
noncomputable def c5778trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffff3ffc3fffcfffff3ff03fffc3ff00fff03ff3cfff0fff
noncomputable def c5778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c5778trl c5778trr
noncomputable def c5778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c5778tl c5778tr
noncomputable def c5778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c5778t⟩
theorem c5778tll_closed : every (GhostNGram.checkLocal c5778M c5778S 2) c5778tll.values = true := by
  decide +kernel
theorem c5778tlr_closed : every (GhostNGram.checkLocal c5778M c5778S 2) c5778tlr.values = true := by
  decide +kernel
theorem c5778tl_closed : every (GhostNGram.checkLocal c5778M c5778S 2) c5778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c5778tll c5778tlr (by decide +kernel) c5778tll_closed c5778tlr_closed
theorem c5778trl_closed : every (GhostNGram.checkLocal c5778M c5778S 2) c5778trl.values = true := by
  decide +kernel
theorem c5778trr_closed : every (GhostNGram.checkLocal c5778M c5778S 2) c5778trr.values = true := by
  decide +kernel
theorem c5778tr_closed : every (GhostNGram.checkLocal c5778M c5778S 2) c5778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c5778trl c5778trr (by decide +kernel) c5778trl_closed c5778trr_closed
theorem c5778t_closed : every (GhostNGram.checkLocal c5778M c5778S 2) c5778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c5778tl c5778tr (by decide +kernel) c5778tl_closed c5778tr_closed
noncomputable def c5778 : VerifiedNonhalting4 := ⟨c5778M,
  GhostNGram.check_neverHalts c5778M c5778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5778t_closed)⟩
noncomputable def c5779M : Machine 4 := unpackMachine4 25090335337
noncomputable def c5779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f233f4ffd0fcffccfc33cccf0300300030c0c3c300f1
noncomputable def c5779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5779t⟩
theorem c5779t_closed : every (GhostNGram.checkLocal c5779M c5779S 1) c5779t.values = true := by
  decide +kernel
noncomputable def c5779 : VerifiedNonhalting4 := ⟨c5779M,
  GhostNGram.check_neverHalts c5779M c5779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5779t_closed)⟩
noncomputable def c5780M : Machine 4 := unpackMachine4 25090335497
noncomputable def c5780tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fc3ffd00fc80ff33fff000f1000c0f0fc3cff033fd
noncomputable def c5780tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff3c3fff0ff00ffff3ff
noncomputable def c5780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c5780tl c5780tr
noncomputable def c5780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c5780t⟩
theorem c5780tl_closed : every (GhostNGram.checkLocal c5780M c5780S 2) c5780tl.values = true := by
  decide +kernel
theorem c5780tr_closed : every (GhostNGram.checkLocal c5780M c5780S 2) c5780tr.values = true := by
  decide +kernel
theorem c5780t_closed : every (GhostNGram.checkLocal c5780M c5780S 2) c5780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c5780tl c5780tr (by decide +kernel) c5780tl_closed c5780tr_closed
noncomputable def c5780 : VerifiedNonhalting4 := ⟨c5780M,
  GhostNGram.check_neverHalts c5780M c5780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5780t_closed)⟩
noncomputable def c5781M : Machine 4 := unpackMachine4 25090335537
noncomputable def c5781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c03f0f0f3cfc
noncomputable def c5781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f20fc4cfd3ff43f3
noncomputable def c5781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5781tl c5781tr
noncomputable def c5781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5781t⟩
theorem c5781tl_closed : every (GhostNGram.checkLocal c5781M c5781S 1) c5781tl.values = true := by
  decide +kernel
theorem c5781tr_closed : every (GhostNGram.checkLocal c5781M c5781S 1) c5781tr.values = true := by
  decide +kernel
theorem c5781t_closed : every (GhostNGram.checkLocal c5781M c5781S 1) c5781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5781tl c5781tr (by decide +kernel) c5781tl_closed c5781tr_closed
noncomputable def c5781 : VerifiedNonhalting4 := ⟨c5781M,
  GhostNGram.check_neverHalts c5781M c5781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5781t_closed)⟩
noncomputable def c5782M : Machine 4 := unpackMachine4 25090359217
noncomputable def c5782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f20fcccfd00c00f13ff7c3f
noncomputable def c5782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5782t⟩
theorem c5782t_closed : every (GhostNGram.checkLocal c5782M c5782S 1) c5782t.values = true := by
  decide +kernel
noncomputable def c5782 : VerifiedNonhalting4 := ⟨c5782M,
  GhostNGram.check_neverHalts c5782M c5782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5782t_closed)⟩
noncomputable def c5783M : Machine 4 := unpackMachine4 25090375437
noncomputable def c5783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c5783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f233f7cfd3ff43f3
noncomputable def c5783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5783tl c5783tr
noncomputable def c5783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5783t⟩
theorem c5783tl_closed : every (GhostNGram.checkLocal c5783M c5783S 1) c5783tl.values = true := by
  decide +kernel
theorem c5783tr_closed : every (GhostNGram.checkLocal c5783M c5783S 1) c5783tr.values = true := by
  decide +kernel
theorem c5783t_closed : every (GhostNGram.checkLocal c5783M c5783S 1) c5783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5783tl c5783tr (by decide +kernel) c5783tl_closed c5783tr_closed
noncomputable def c5783 : VerifiedNonhalting4 := ⟨c5783M,
  GhostNGram.check_neverHalts c5783M c5783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5783t_closed)⟩
noncomputable def c5784M : Machine 4 := unpackMachine4 25160695217
noncomputable def c5784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700dcc34f3000c0c300cc00f1
noncomputable def c5784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcfcecf343f233383f3
noncomputable def c5784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c5784tl c5784tr
noncomputable def c5784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5784t⟩
theorem c5784tl_closed : every (GhostNGram.checkLocal c5784M c5784S 1) c5784tl.values = true := by
  decide +kernel
theorem c5784tr_closed : every (GhostNGram.checkLocal c5784M c5784S 1) c5784tr.values = true := by
  decide +kernel
theorem c5784t_closed : every (GhostNGram.checkLocal c5784M c5784S 1) c5784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c5784tl c5784tr (by decide +kernel) c5784tl_closed c5784tr_closed
noncomputable def c5784 : VerifiedNonhalting4 := ⟨c5784M,
  GhostNGram.check_neverHalts c5784M c5784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5784t_closed)⟩
noncomputable def c5785M : Machine 4 := unpackMachine4 25160775217
noncomputable def c5785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f43f1c0f4ff000c0cf00fc00f1
noncomputable def c5785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcfcecff43f233383f3
noncomputable def c5785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5785tl c5785tr
noncomputable def c5785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5785t⟩
theorem c5785tl_closed : every (GhostNGram.checkLocal c5785M c5785S 1) c5785tl.values = true := by
  decide +kernel
theorem c5785tr_closed : every (GhostNGram.checkLocal c5785M c5785S 1) c5785tr.values = true := by
  decide +kernel
theorem c5785t_closed : every (GhostNGram.checkLocal c5785M c5785S 1) c5785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5785tl c5785tr (by decide +kernel) c5785tl_closed c5785tr_closed
noncomputable def c5785 : VerifiedNonhalting4 := ⟨c5785M,
  GhostNGram.check_neverHalts c5785M c5785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5785t_closed)⟩
noncomputable def c5786M : Machine 4 := unpackMachine4 25173447377
noncomputable def c5786tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323c33f0c03c7c0c00c000c303030c
noncomputable def c5786tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc38c0ef03bff2fccbcf20fc800e
noncomputable def c5786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5786tll c5786tlr
noncomputable def c5786trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccf33fcccc33f338fceff3bc33
noncomputable def c5786trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccffffcfc3ffcffcff
noncomputable def c5786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c5786trl c5786trr
noncomputable def c5786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c5786tl c5786tr
noncomputable def c5786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5786t⟩
theorem c5786tll_closed : every (GhostNGram.checkLocal c5786M c5786S 1) c5786tll.values = true := by
  decide +kernel
theorem c5786tlr_closed : every (GhostNGram.checkLocal c5786M c5786S 1) c5786tlr.values = true := by
  decide +kernel
theorem c5786tl_closed : every (GhostNGram.checkLocal c5786M c5786S 1) c5786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5786tll c5786tlr (by decide +kernel) c5786tll_closed c5786tlr_closed
theorem c5786trl_closed : every (GhostNGram.checkLocal c5786M c5786S 1) c5786trl.values = true := by
  decide +kernel
theorem c5786trr_closed : every (GhostNGram.checkLocal c5786M c5786S 1) c5786trr.values = true := by
  decide +kernel
theorem c5786tr_closed : every (GhostNGram.checkLocal c5786M c5786S 1) c5786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c5786trl c5786trr (by decide +kernel) c5786trl_closed c5786trr_closed
theorem c5786t_closed : every (GhostNGram.checkLocal c5786M c5786S 1) c5786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c5786tl c5786tr (by decide +kernel) c5786tl_closed c5786tr_closed
noncomputable def c5786 : VerifiedNonhalting4 := ⟨c5786M,
  GhostNGram.check_neverHalts c5786M c5786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5786t_closed)⟩
noncomputable def c5787M : Machine 4 := unpackMachine4 25189447237
noncomputable def c5787tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc03330cc333300c00c30300033c0c
noncomputable def c5787tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf1f3c40f1cf30fccff330f1
noncomputable def c5787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c5787tll c5787tlr
noncomputable def c5787trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cff8ffefffbcfe3fcbff233f83fe
noncomputable def c5787trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff3fcfff333fc3ff
noncomputable def c5787tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c5787trl c5787trr
noncomputable def c5787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5787tl c5787tr
noncomputable def c5787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5787t⟩
theorem c5787tll_closed : every (GhostNGram.checkLocal c5787M c5787S 1) c5787tll.values = true := by
  decide +kernel
theorem c5787tlr_closed : every (GhostNGram.checkLocal c5787M c5787S 1) c5787tlr.values = true := by
  decide +kernel
theorem c5787tl_closed : every (GhostNGram.checkLocal c5787M c5787S 1) c5787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c5787tll c5787tlr (by decide +kernel) c5787tll_closed c5787tlr_closed
theorem c5787trl_closed : every (GhostNGram.checkLocal c5787M c5787S 1) c5787trl.values = true := by
  decide +kernel
theorem c5787trr_closed : every (GhostNGram.checkLocal c5787M c5787S 1) c5787trr.values = true := by
  decide +kernel
theorem c5787tr_closed : every (GhostNGram.checkLocal c5787M c5787S 1) c5787tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c5787trl c5787trr (by decide +kernel) c5787trl_closed c5787trr_closed
theorem c5787t_closed : every (GhostNGram.checkLocal c5787M c5787S 1) c5787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5787tl c5787tr (by decide +kernel) c5787tl_closed c5787tr_closed
noncomputable def c5787 : VerifiedNonhalting4 := ⟨c5787M,
  GhostNGram.check_neverHalts c5787M c5787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5787t_closed)⟩
noncomputable def c5788M : Machine 4 := unpackMachine4 25189447337
noncomputable def c5788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe0fc8cfe0fcffccfc33cccf0300300030c0c3c300f1
noncomputable def c5788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5788t⟩
theorem c5788t_closed : every (GhostNGram.checkLocal c5788M c5788S 1) c5788t.values = true := by
  decide +kernel
noncomputable def c5788 : VerifiedNonhalting4 := ⟨c5788M,
  GhostNGram.check_neverHalts c5788M c5788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5788t_closed)⟩
noncomputable def c5789M : Machine 4 := unpackMachine4 25189447397
noncomputable def c5789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcf3f0fccc3f03fccfe03c43f2f330030f033f0cff30ffe
noncomputable def c5789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5789t⟩
theorem c5789t_closed : every (GhostNGram.checkLocal c5789M c5789S 1) c5789t.values = true := by
  decide +kernel
noncomputable def c5789 : VerifiedNonhalting4 := ⟨c5789M,
  GhostNGram.check_neverHalts c5789M c5789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5789t_closed)⟩
noncomputable def c5790M : Machine 4 := unpackMachine4 25189447497
noncomputable def c5790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbc320fcbffc00c3c3cf3f00f1
noncomputable def c5790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c5790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c5790tl c5790tr
noncomputable def c5790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5790t⟩
theorem c5790tl_closed : every (GhostNGram.checkLocal c5790M c5790S 1) c5790tl.values = true := by
  decide +kernel
theorem c5790tr_closed : every (GhostNGram.checkLocal c5790M c5790S 1) c5790tr.values = true := by
  decide +kernel
theorem c5790t_closed : every (GhostNGram.checkLocal c5790M c5790S 1) c5790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c5790tl c5790tr (by decide +kernel) c5790tl_closed c5790tr_closed
noncomputable def c5790 : VerifiedNonhalting4 := ⟨c5790M,
  GhostNGram.check_neverHalts c5790M c5790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5790t_closed)⟩
noncomputable def c5791M : Machine 4 := unpackMachine4 25189447537
noncomputable def c5791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c03f0f0f3cfc
noncomputable def c5791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffe0fc43f233f83f3
noncomputable def c5791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5791tl c5791tr
noncomputable def c5791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5791t⟩
theorem c5791tl_closed : every (GhostNGram.checkLocal c5791M c5791S 1) c5791tl.values = true := by
  decide +kernel
theorem c5791tr_closed : every (GhostNGram.checkLocal c5791M c5791S 1) c5791tr.values = true := by
  decide +kernel
theorem c5791t_closed : every (GhostNGram.checkLocal c5791M c5791S 1) c5791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5791tl c5791tr (by decide +kernel) c5791tl_closed c5791tr_closed
noncomputable def c5791 : VerifiedNonhalting4 := ⟨c5791M,
  GhostNGram.check_neverHalts c5791M c5791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5791t_closed)⟩
noncomputable def c5792M : Machine 4 := unpackMachine4 25189447577
noncomputable def c5792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3ff83f333fc0f10fcbcfc00c3c3cfff0cfe
noncomputable def c5792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5792t⟩
theorem c5792t_closed : every (GhostNGram.checkLocal c5792M c5792S 1) c5792t.values = true := by
  decide +kernel
noncomputable def c5792 : VerifiedNonhalting4 := ⟨c5792M,
  GhostNGram.check_neverHalts c5792M c5792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5792t_closed)⟩
noncomputable def c5793M : Machine 4 := unpackMachine4 25189447597
noncomputable def c5793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3ff83f333fc0f10fcbcfc00c3c3cfff0cfe
noncomputable def c5793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5793t⟩
theorem c5793t_closed : every (GhostNGram.checkLocal c5793M c5793S 1) c5793t.values = true := by
  decide +kernel
noncomputable def c5793 : VerifiedNonhalting4 := ⟨c5793M,
  GhostNGram.check_neverHalts c5793M c5793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5793t_closed)⟩
noncomputable def c5794M : Machine 4 := unpackMachine4 25205447377
noncomputable def c5794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cf83f10cc83f20f30fcc00c00f033300f1
noncomputable def c5794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcff333fc3fffff8cf333fbcfe3ff83f3
noncomputable def c5794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c5794tl c5794tr
noncomputable def c5794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5794t⟩
theorem c5794tl_closed : every (GhostNGram.checkLocal c5794M c5794S 1) c5794tl.values = true := by
  decide +kernel
theorem c5794tr_closed : every (GhostNGram.checkLocal c5794M c5794S 1) c5794tr.values = true := by
  decide +kernel
theorem c5794t_closed : every (GhostNGram.checkLocal c5794M c5794S 1) c5794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c5794tl c5794tr (by decide +kernel) c5794tl_closed c5794tr_closed
noncomputable def c5794 : VerifiedNonhalting4 := ⟨c5794M,
  GhostNGram.check_neverHalts c5794M c5794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5794t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
