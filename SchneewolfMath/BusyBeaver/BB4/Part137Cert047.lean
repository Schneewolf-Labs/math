import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c3965M : Machine 4 := unpackMachine4 20542883537
noncomputable def c3965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfe3fcbc3efff83c10cc83fc00c03f00304cf2
noncomputable def c3965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3965t⟩
theorem c3965t_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965t.values = true := by
  decide +kernel
noncomputable def c3965 : VerifiedNonhalting4 := ⟨c3965M,
  GhostNGram.check_neverHalts c3965M c3965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3965t_closed)⟩
noncomputable def c3966M : Machine 4 := unpackMachine4 20542883557
noncomputable def c3966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff0fbcfefff833233c80c100c03fc0f04ff2
noncomputable def c3966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3966t⟩
theorem c3966t_closed : every (GhostNGram.checkLocal c3966M c3966S 1) c3966t.values = true := by
  decide +kernel
noncomputable def c3966 : VerifiedNonhalting4 := ⟨c3966M,
  GhostNGram.check_neverHalts c3966M c3966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3966t_closed)⟩
noncomputable def c3967M : Machine 4 := unpackMachine4 20542883577
noncomputable def c3967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc833233c80c100c03f00ff03c1
noncomputable def c3967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffef0f8cfef3fbffe
noncomputable def c3967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3967tl c3967tr
noncomputable def c3967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3967t⟩
theorem c3967tl_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967tl.values = true := by
  decide +kernel
theorem c3967tr_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967tr.values = true := by
  decide +kernel
theorem c3967t_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3967tl c3967tr (by decide +kernel) c3967tl_closed c3967tr_closed
noncomputable def c3967 : VerifiedNonhalting4 := ⟨c3967M,
  GhostNGram.check_neverHalts c3967M c3967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3967t_closed)⟩
noncomputable def c3968M : Machine 4 := unpackMachine4 20606883597
noncomputable def c3968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffef0fbcfe0f0c33233c83fc00c00fc0304ff2
noncomputable def c3968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3968t⟩
theorem c3968t_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968t.values = true := by
  decide +kernel
noncomputable def c3968 : VerifiedNonhalting4 := ⟨c3968M,
  GhostNGram.check_neverHalts c3968M c3968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3968t_closed)⟩
noncomputable def c3969M : Machine 4 := unpackMachine4 20734883597
noncomputable def c3969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83c3f0f8cf23fc80c100c03fc0cc80fe
noncomputable def c3969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3969t⟩
theorem c3969t_closed : every (GhostNGram.checkLocal c3969M c3969S 1) c3969t.values = true := by
  decide +kernel
noncomputable def c3969 : VerifiedNonhalting4 := ⟨c3969M,
  GhostNGram.check_neverHalts c3969M c3969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3969t_closed)⟩
noncomputable def c3970M : Machine 4 := unpackMachine4 20798883597
noncomputable def c3970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3c3f3fbffe03fcff20cc8cf203040300fc03fc0f07c3e
noncomputable def c3970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3970t⟩
theorem c3970t_closed : every (GhostNGram.checkLocal c3970M c3970S 1) c3970t.values = true := by
  decide +kernel
noncomputable def c3970 : VerifiedNonhalting4 := ⟨c3970M,
  GhostNGram.check_neverHalts c3970M c3970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3970t_closed)⟩
noncomputable def c3971M : Machine 4 := unpackMachine4 20926883597
noncomputable def c3971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbf3ef3f83c33fc833233c83fc00c03300307c3e
noncomputable def c3971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3971t⟩
theorem c3971t_closed : every (GhostNGram.checkLocal c3971M c3971S 1) c3971t.values = true := by
  decide +kernel
noncomputable def c3971 : VerifiedNonhalting4 := ⟨c3971M,
  GhostNGram.check_neverHalts c3971M c3971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3971t_closed)⟩
noncomputable def c3972M : Machine 4 := unpackMachine4 20990883597
noncomputable def c3972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf32f0c803230c83320307ffc0c043fc00c03f03ff03c1
noncomputable def c3972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0f0ccff0ffff3ef3fbff2f3c8ff2f0fbffe
noncomputable def c3972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3972tl c3972tr
noncomputable def c3972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3972t⟩
theorem c3972tl_closed : every (GhostNGram.checkLocal c3972M c3972S 1) c3972tl.values = true := by
  decide +kernel
theorem c3972tr_closed : every (GhostNGram.checkLocal c3972M c3972S 1) c3972tr.values = true := by
  decide +kernel
theorem c3972t_closed : every (GhostNGram.checkLocal c3972M c3972S 1) c3972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3972tl c3972tr (by decide +kernel) c3972tl_closed c3972tr_closed
noncomputable def c3972 : VerifiedNonhalting4 := ⟨c3972M,
  GhostNGram.check_neverHalts c3972M c3972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3972t_closed)⟩
noncomputable def c3973M : Machine 4 := unpackMachine4 21054883597
noncomputable def c3973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3fbffe0f0ccf23fc80c100c03fc0ccbc3e
noncomputable def c3973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3973t⟩
theorem c3973t_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973t.values = true := by
  decide +kernel
noncomputable def c3973 : VerifiedNonhalting4 := ⟨c3973M,
  GhostNGram.check_neverHalts c3973M c3973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3973t_closed)⟩
noncomputable def c3974M : Machine 4 := unpackMachine4 21118883597
noncomputable def c3974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0f0ccff000fcfefff8303f0f8cf23fc80c100c03fc0ccbf3e
noncomputable def c3974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3974t⟩
theorem c3974t_closed : every (GhostNGram.checkLocal c3974M c3974S 1) c3974t.values = true := by
  decide +kernel
noncomputable def c3974 : VerifiedNonhalting4 := ⟨c3974M,
  GhostNGram.check_neverHalts c3974M c3974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3974t_closed)⟩
noncomputable def c3975M : Machine 4 := unpackMachine4 21246883597
noncomputable def c3975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10f043fc00c03f033f0ffc
noncomputable def c3975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe3fcbc3ef3f83f3
noncomputable def c3975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3975tl c3975tr
noncomputable def c3975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3975t⟩
theorem c3975tl_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975tl.values = true := by
  decide +kernel
theorem c3975tr_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975tr.values = true := by
  decide +kernel
theorem c3975t_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3975tl c3975tr (by decide +kernel) c3975tl_closed c3975tr_closed
noncomputable def c3975 : VerifiedNonhalting4 := ⟨c3975M,
  GhostNGram.check_neverHalts c3975M c3975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3975t_closed)⟩
noncomputable def c3976M : Machine 4 := unpackMachine4 21374883597
noncomputable def c3976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc833233c80c100c03f00ff03c1
noncomputable def c3976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe33fbcfe3ff83f3
noncomputable def c3976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3976tl c3976tr
noncomputable def c3976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3976t⟩
theorem c3976tl_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976tl.values = true := by
  decide +kernel
theorem c3976tr_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976tr.values = true := by
  decide +kernel
theorem c3976t_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3976tl c3976tr (by decide +kernel) c3976tl_closed c3976tr_closed
noncomputable def c3976 : VerifiedNonhalting4 := ⟨c3976M,
  GhostNGram.check_neverHalts c3976M c3976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3976t_closed)⟩
noncomputable def c3977M : Machine 4 := unpackMachine4 21438883597
noncomputable def c3977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3fbffe0fcccf23fc80c100c03fc0ccbc3e
noncomputable def c3977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3977t⟩
theorem c3977t_closed : every (GhostNGram.checkLocal c3977M c3977S 1) c3977t.values = true := by
  decide +kernel
noncomputable def c3977 : VerifiedNonhalting4 := ⟨c3977M,
  GhostNGram.check_neverHalts c3977M c3977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3977t_closed)⟩
noncomputable def c3978M : Machine 4 := unpackMachine4 21566883597
noncomputable def c3978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbc3ef3f83f333c83c10cc83fc00c03f00304ff2
noncomputable def c3978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3978t⟩
theorem c3978t_closed : every (GhostNGram.checkLocal c3978M c3978S 1) c3978t.values = true := by
  decide +kernel
noncomputable def c3978 : VerifiedNonhalting4 := ⟨c3978M,
  GhostNGram.check_neverHalts c3978M c3978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3978t_closed)⟩
noncomputable def c3979M : Machine 4 := unpackMachine4 21630883597
noncomputable def c3979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffef0fbcfe0fcc33233c80c100c03fc0f04ff2
noncomputable def c3979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3979t⟩
theorem c3979t_closed : every (GhostNGram.checkLocal c3979M c3979S 1) c3979t.values = true := by
  decide +kernel
noncomputable def c3979 : VerifiedNonhalting4 := ⟨c3979M,
  GhostNGram.check_neverHalts c3979M c3979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3979t_closed)⟩
noncomputable def c3980M : Machine 4 := unpackMachine4 21694883597
noncomputable def c3980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20cc8cf20fc80c100c03f00ff03c1
noncomputable def c3980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe33fbcfe3ff83f3
noncomputable def c3980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3980tl c3980tr
noncomputable def c3980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3980t⟩
theorem c3980tl_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980tl.values = true := by
  decide +kernel
theorem c3980tr_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980tr.values = true := by
  decide +kernel
theorem c3980t_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3980tl c3980tr (by decide +kernel) c3980tl_closed c3980tr_closed
noncomputable def c3980 : VerifiedNonhalting4 := ⟨c3980M,
  GhostNGram.check_neverHalts c3980M c3980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3980t_closed)⟩
noncomputable def c3981M : Machine 4 := unpackMachine4 21758883597
noncomputable def c3981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3fbffe0fcccf23fc80c100c03fc0ccbc3e
noncomputable def c3981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3981t⟩
theorem c3981t_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981t.values = true := by
  decide +kernel
noncomputable def c3981 : VerifiedNonhalting4 := ⟨c3981M,
  GhostNGram.check_neverHalts c3981M c3981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3981t_closed)⟩
noncomputable def c3982M : Machine 4 := unpackMachine4 21822891237
noncomputable def c3982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cc8cf2f0f80c100c000c03303cd
noncomputable def c3982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3982t⟩
theorem c3982t_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982t.values = true := by
  decide +kernel
noncomputable def c3982 : VerifiedNonhalting4 := ⟨c3982M,
  GhostNGram.check_neverHalts c3982M c3982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3982t_closed)⟩
noncomputable def c3983M : Machine 4 := unpackMachine4 21822891257
noncomputable def c3983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cc8cf2f0f800d00c00cc03043cd
noncomputable def c3983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3983t⟩
theorem c3983t_closed : every (GhostNGram.checkLocal c3983M c3983S 1) c3983t.values = true := by
  decide +kernel
noncomputable def c3983 : VerifiedNonhalting4 := ⟨c3983M,
  GhostNGram.check_neverHalts c3983M c3983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3983t_closed)⟩
noncomputable def c3984M : Machine 4 := unpackMachine4 21822891297
noncomputable def c3984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33cbc3e00fc3cd00c00cc0304332
noncomputable def c3984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3984t⟩
theorem c3984t_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984t.values = true := by
  decide +kernel
noncomputable def c3984 : VerifiedNonhalting4 := ⟨c3984M,
  GhostNGram.check_neverHalts c3984M c3984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3984t_closed)⟩
noncomputable def c3985M : Machine 4 := unpackMachine4 21822891337
noncomputable def c3985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fccf2f0fbf3e03043cd00c03300330332
noncomputable def c3985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3985t⟩
theorem c3985t_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985t.values = true := by
  decide +kernel
noncomputable def c3985 : VerifiedNonhalting4 := ⟨c3985M,
  GhostNGram.check_neverHalts c3985M c3985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3985t_closed)⟩
noncomputable def c3986M : Machine 4 := unpackMachine4 21822891377
noncomputable def c3986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccf2f0f83cd00c00cc0304332
noncomputable def c3986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3986t⟩
theorem c3986t_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986t.values = true := by
  decide +kernel
noncomputable def c3986 : VerifiedNonhalting4 := ⟨c3986M,
  GhostNGram.check_neverHalts c3986M c3986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3986t_closed)⟩
noncomputable def c3987M : Machine 4 := unpackMachine4 21822891437
noncomputable def c3987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd33370c1c3f00c1033703c30f3c3000c0c3000f00fc
noncomputable def c3987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcf2fcc8cf2f0f8332ccc8fcd0f373cdff34f32
noncomputable def c3987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3987tl c3987tr
noncomputable def c3987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3987t⟩
theorem c3987tl_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987tl.values = true := by
  decide +kernel
theorem c3987tr_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987tr.values = true := by
  decide +kernel
theorem c3987t_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3987tl c3987tr (by decide +kernel) c3987tl_closed c3987tr_closed
noncomputable def c3987 : VerifiedNonhalting4 := ⟨c3987M,
  GhostNGram.check_neverHalts c3987M c3987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3987t_closed)⟩
noncomputable def c3988M : Machine 4 := unpackMachine4 21822891477
noncomputable def c3988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20f3433233c80c100c00fc0ff03c1
noncomputable def c3988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcffef0f8cfef3fbffe
noncomputable def c3988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3988tl c3988tr
noncomputable def c3988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3988t⟩
theorem c3988tl_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tl.values = true := by
  decide +kernel
theorem c3988tr_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tr.values = true := by
  decide +kernel
theorem c3988t_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3988tl c3988tr (by decide +kernel) c3988tl_closed c3988tr_closed
noncomputable def c3988 : VerifiedNonhalting4 := ⟨c3988M,
  GhostNGram.check_neverHalts c3988M c3988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3988t_closed)⟩
noncomputable def c3989M : Machine 4 := unpackMachine4 21822891537
noncomputable def c3989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cfff0f8cf23fcbcfe0f340c10f040fc00c03f00ff0332
noncomputable def c3989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3989t⟩
theorem c3989t_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989t.values = true := by
  decide +kernel
noncomputable def c3989 : VerifiedNonhalting4 := ⟨c3989M,
  GhostNGram.check_neverHalts c3989M c3989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3989t_closed)⟩
noncomputable def c3990M : Machine 4 := unpackMachine4 21822891557
noncomputable def c3990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3f8ff2f0fbffe0cc83c10f343fc00c00fc0304cf2
noncomputable def c3990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3990t⟩
theorem c3990t_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990t.values = true := by
  decide +kernel
noncomputable def c3990 : VerifiedNonhalting4 := ⟨c3990M,
  GhostNGram.check_neverHalts c3990M c3990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3990t_closed)⟩
noncomputable def c3991M : Machine 4 := unpackMachine4 21822891577
noncomputable def c3991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20f3433233c80c100c00fc0ff03c1
noncomputable def c3991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffef0f8cfef3fbffe
noncomputable def c3991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3991tl c3991tr
noncomputable def c3991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3991t⟩
theorem c3991tl_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991tl.values = true := by
  decide +kernel
theorem c3991tr_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991tr.values = true := by
  decide +kernel
theorem c3991t_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3991tl c3991tr (by decide +kernel) c3991tl_closed c3991tr_closed
noncomputable def c3991 : VerifiedNonhalting4 := ⟨c3991M,
  GhostNGram.check_neverHalts c3991M c3991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3991t_closed)⟩
noncomputable def c3992M : Machine 4 := unpackMachine4 21822899217
noncomputable def c3992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff340320f373cd3f3400d03340c100c0001c3070cd
noncomputable def c3992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf2f3cbc3eccc8f3230cbc320ccbf32
noncomputable def c3992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3992tl c3992tr
noncomputable def c3992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3992t⟩
theorem c3992tl_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992tl.values = true := by
  decide +kernel
theorem c3992tr_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992tr.values = true := by
  decide +kernel
theorem c3992t_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3992tl c3992tr (by decide +kernel) c3992tl_closed c3992tr_closed
noncomputable def c3992 : VerifiedNonhalting4 := ⟨c3992M,
  GhostNGram.check_neverHalts c3992M c3992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3992t_closed)⟩
noncomputable def c3993M : Machine 4 := unpackMachine4 22206907217
noncomputable def c3993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3c333fc3fe03fbcfefffbc3e33c8ff20f340300cc00c10ccbf3e
noncomputable def c3993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3993t⟩
theorem c3993t_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993t.values = true := by
  decide +kernel
noncomputable def c3993 : VerifiedNonhalting4 := ⟨c3993M,
  GhostNGram.check_neverHalts c3993M c3993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3993t_closed)⟩
noncomputable def c3994M : Machine 4 := unpackMachine4 22846907217
noncomputable def c3994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3f333fc3fe03fbcfefff8ff20cc8cf20f040300fc00c10f37c3e
noncomputable def c3994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3994t⟩
theorem c3994t_closed : every (GhostNGram.checkLocal c3994M c3994S 1) c3994t.values = true := by
  decide +kernel
noncomputable def c3994 : VerifiedNonhalting4 := ⟨c3994M,
  GhostNGram.check_neverHalts c3994M c3994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3994t_closed)⟩
noncomputable def c3995M : Machine 4 := unpackMachine4 21822915217
noncomputable def c3995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03ffcfefff8cff3fc833233c83c100c00c10f37c3e
noncomputable def c3995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3995t⟩
theorem c3995t_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995t.values = true := by
  decide +kernel
noncomputable def c3995 : VerifiedNonhalting4 := ⟨c3995M,
  GhostNGram.check_neverHalts c3995M c3995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3995t_closed)⟩
noncomputable def c3996M : Machine 4 := unpackMachine4 21822931217
noncomputable def c3996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfef0fbf3efff833233c80c100c03300f34ff2
noncomputable def c3996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3996t⟩
theorem c3996t_closed : every (GhostNGram.checkLocal c3996M c3996S 1) c3996t.values = true := by
  decide +kernel
noncomputable def c3996 : VerifiedNonhalting4 := ⟨c3996M,
  GhostNGram.check_neverHalts c3996M c3996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3996t_closed)⟩
noncomputable def c3997M : Machine 4 := unpackMachine4 21822939217
noncomputable def c3997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc32ff340320f34f0dfc34fcdf03400d303430100c0001030430d
noncomputable def c3997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffffbf3ef3f8cffffcbcf23fcbf320cc8f3233cbc3e
noncomputable def c3997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3997tl c3997tr
noncomputable def c3997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3997t⟩
theorem c3997tl_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997tl.values = true := by
  decide +kernel
theorem c3997tr_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997tr.values = true := by
  decide +kernel
theorem c3997t_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3997tl c3997tr (by decide +kernel) c3997tl_closed c3997tr_closed
noncomputable def c3997 : VerifiedNonhalting4 := ⟨c3997M,
  GhostNGram.check_neverHalts c3997M c3997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3997t_closed)⟩
noncomputable def c3998M : Machine 4 := unpackMachine4 21822947217
noncomputable def c3998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffc3ef3fbffe0cc8cf200c00c10f34ff2
noncomputable def c3998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3998t⟩
theorem c3998t_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998t.values = true := by
  decide +kernel
noncomputable def c3998 : VerifiedNonhalting4 := ⟨c3998M,
  GhostNGram.check_neverHalts c3998M c3998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3998t_closed)⟩
noncomputable def c3999M : Machine 4 := unpackMachine4 21886955217
noncomputable def c3999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0c0ccfff3f8ff2f0fbffe0cc83c10f343f000c00f00304cf2
noncomputable def c3999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3999t⟩
theorem c3999t_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999t.values = true := by
  decide +kernel
noncomputable def c3999 : VerifiedNonhalting4 := ⟨c3999M,
  GhostNGram.check_neverHalts c3999M c3999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3999t_closed)⟩
noncomputable def c4000M : Machine 4 := unpackMachine4 22206955217
noncomputable def c4000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffefcfbcfe0c0ccf23fc83cd00c00c10ccbc3e
noncomputable def c4000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4000t⟩
theorem c4000t_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000t.values = true := by
  decide +kernel
noncomputable def c4000 : VerifiedNonhalting4 := ⟨c4000M,
  GhostNGram.check_neverHalts c4000M c4000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4000t_closed)⟩
noncomputable def c4001M : Machine 4 := unpackMachine4 22526955217
noncomputable def c4001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbc3ef3f833333c83cd0cc8ff000c0cf00304ff2
noncomputable def c4001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4001t⟩
theorem c4001t_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001t.values = true := by
  decide +kernel
noncomputable def c4001 : VerifiedNonhalting4 := ⟨c4001M,
  GhostNGram.check_neverHalts c4001M c4001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4001t_closed)⟩
noncomputable def c4002M : Machine 4 := unpackMachine4 22846955217
noncomputable def c4002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0ccccfff3fbc3efcfbffe33c83cd0cc80c100c00f00f04ff2
noncomputable def c4002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4002t⟩
theorem c4002t_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002t.values = true := by
  decide +kernel
noncomputable def c4002 : VerifiedNonhalting4 := ⟨c4002M,
  GhostNGram.check_neverHalts c4002M c4002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4002t_closed)⟩
noncomputable def c4003M : Machine 4 := unpackMachine4 21822971237
noncomputable def c4003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3043fdcff7ccc00c300c33300c1
noncomputable def c4003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3cbc3e33fff320ccb3323cc8cf2
noncomputable def c4003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4003tl c4003tr
noncomputable def c4003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4003t⟩
theorem c4003tl_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003tl.values = true := by
  decide +kernel
theorem c4003tr_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003tr.values = true := by
  decide +kernel
theorem c4003t_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4003tl c4003tr (by decide +kernel) c4003tl_closed c4003tr_closed
noncomputable def c4003 : VerifiedNonhalting4 := ⟨c4003M,
  GhostNGram.check_neverHalts c4003M c4003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4003t_closed)⟩
noncomputable def c4004M : Machine 4 := unpackMachine4 21822971257
noncomputable def c4004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff40fdc30703dc3f7cccc004c0c00c0c3033300c1
noncomputable def c4004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33cbcf2f0fb3323ccbc32fff4c320ccbf32
noncomputable def c4004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4004tl c4004tr
noncomputable def c4004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4004t⟩
theorem c4004tl_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004tl.values = true := by
  decide +kernel
theorem c4004tr_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004tr.values = true := by
  decide +kernel
theorem c4004t_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4004tl c4004tr (by decide +kernel) c4004tl_closed c4004tr_closed
noncomputable def c4004 : VerifiedNonhalting4 := ⟨c4004M,
  GhostNGram.check_neverHalts c4004M c4004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4004t_closed)⟩
noncomputable def c4005M : Machine 4 := unpackMachine4 21822971337
noncomputable def c4005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fccf2f0fbf3e03043fd00c030c3330332
noncomputable def c4005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4005t⟩
theorem c4005t_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005t.values = true := by
  decide +kernel
noncomputable def c4005 : VerifiedNonhalting4 := ⟨c4005M,
  GhostNGram.check_neverHalts c4005M c4005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4005t_closed)⟩
noncomputable def c4006M : Machine 4 := unpackMachine4 21822971357
noncomputable def c4006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc33233cbc3e030433d00c0cf033303fd
noncomputable def c4006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4006t⟩
theorem c4006t_closed : every (GhostNGram.checkLocal c4006M c4006S 1) c4006t.values = true := by
  decide +kernel
noncomputable def c4006 : VerifiedNonhalting4 := ⟨c4006M,
  GhostNGram.check_neverHalts c4006M c4006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4006t_closed)⟩
noncomputable def c4007M : Machine 4 := unpackMachine4 21822971397
noncomputable def c4007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3efcf833f0ff433200c0ccc0304cf2
noncomputable def c4007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4007t⟩
theorem c4007t_closed : every (GhostNGram.checkLocal c4007M c4007S 1) c4007t.values = true := by
  decide +kernel
noncomputable def c4007 : VerifiedNonhalting4 := ⟨c4007M,
  GhostNGram.check_neverHalts c4007M c4007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4007t_closed)⟩
noncomputable def c4008M : Machine 4 := unpackMachine4 21822971437
noncomputable def c4008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3e33fc3323ff7ffd33cbcfd0304cfd33f0030f0c3c3cf3f03fd
noncomputable def c4008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4008t⟩
theorem c4008t_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008t.values = true := by
  decide +kernel
noncomputable def c4008 : VerifiedNonhalting4 := ⟨c4008M,
  GhostNGram.check_neverHalts c4008M c4008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4008t_closed)⟩
noncomputable def c4009M : Machine 4 := unpackMachine4 21822971457
noncomputable def c4009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdf0f40c10f04cfdfff3cfc3ff3c3c00c3c3033f3c01
noncomputable def c4009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffff80fff3fcc3ef0f8cf2fff43323fcbcfe
noncomputable def c4009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4009tl c4009tr
noncomputable def c4009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4009t⟩
theorem c4009tl_closed : every (GhostNGram.checkLocal c4009M c4009S 1) c4009tl.values = true := by
  decide +kernel
theorem c4009tr_closed : every (GhostNGram.checkLocal c4009M c4009S 1) c4009tr.values = true := by
  decide +kernel
theorem c4009t_closed : every (GhostNGram.checkLocal c4009M c4009S 1) c4009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4009tl c4009tr (by decide +kernel) c4009tl_closed c4009tr_closed
noncomputable def c4009 : VerifiedNonhalting4 := ⟨c4009M,
  GhostNGram.check_neverHalts c4009M c4009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4009t_closed)⟩
noncomputable def c4010M : Machine 4 := unpackMachine4 21822971477
noncomputable def c4010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccf2f0f83fd00c0cfc0304332
noncomputable def c4010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4010t⟩
theorem c4010t_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010t.values = true := by
  decide +kernel
noncomputable def c4010 : VerifiedNonhalting4 := ⟨c4010M,
  GhostNGram.check_neverHalts c4010M c4010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4010t_closed)⟩
noncomputable def c4011M : Machine 4 := unpackMachine4 21822971537
noncomputable def c4011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffffe33ffc3e33c8ff2f3f83fd03043c10ff00300fc0cfc3ff0332
noncomputable def c4011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4011t⟩
theorem c4011t_closed : every (GhostNGram.checkLocal c4011M c4011S 1) c4011t.values = true := by
  decide +kernel
noncomputable def c4011 : VerifiedNonhalting4 := ⟨c4011M,
  GhostNGram.check_neverHalts c4011M c4011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4011t_closed)⟩
noncomputable def c4012M : Machine 4 := unpackMachine4 21822971557
noncomputable def c4012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccf2f0f83fd00c0cfc0304332
noncomputable def c4012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4012t⟩
theorem c4012t_closed : every (GhostNGram.checkLocal c4012M c4012S 1) c4012t.values = true := by
  decide +kernel
noncomputable def c4012 : VerifiedNonhalting4 := ⟨c4012M,
  GhostNGram.check_neverHalts c4012M c4012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4012t_closed)⟩
noncomputable def c4013M : Machine 4 := unpackMachine4 21822971597
noncomputable def c4013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fff3f8ff2f0fbffe0cc83c10ff4ffc00c0cfc0304cf2
noncomputable def c4013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4013t⟩
theorem c4013t_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013t.values = true := by
  decide +kernel
noncomputable def c4013 : VerifiedNonhalting4 := ⟨c4013M,
  GhostNGram.check_neverHalts c4013M c4013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4013t_closed)⟩
noncomputable def c4014M : Machine 4 := unpackMachine4 21822979217
noncomputable def c4014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd0ccbcfd0ff4ffd0f07c3d00c3c010304cfd
noncomputable def c4014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff3fbffe3fc8c3ef0f80ff
noncomputable def c4014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4014tl c4014tr
noncomputable def c4014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4014t⟩
theorem c4014tl_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014tl.values = true := by
  decide +kernel
theorem c4014tr_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014tr.values = true := by
  decide +kernel
theorem c4014t_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4014tl c4014tr (by decide +kernel) c4014tl_closed c4014tr_closed
noncomputable def c4014 : VerifiedNonhalting4 := ⟨c4014M,
  GhostNGram.check_neverHalts c4014M c4014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4014t_closed)⟩
noncomputable def c4015M : Machine 4 := unpackMachine4 21822987217
noncomputable def c4015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3ff8cfef3fbffe3fc833233c83c100c00c10ff7c3e
noncomputable def c4015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4015t⟩
theorem c4015t_closed : every (GhostNGram.checkLocal c4015M c4015S 1) c4015t.values = true := by
  decide +kernel
noncomputable def c4015 : VerifiedNonhalting4 := ⟨c4015M,
  GhostNGram.check_neverHalts c4015M c4015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4015t_closed)⟩
noncomputable def c4016M : Machine 4 := unpackMachine4 21822995217
noncomputable def c4016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff33cbc3e0ff40300304332
noncomputable def c4016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4016t⟩
theorem c4016t_closed : every (GhostNGram.checkLocal c4016M c4016S 1) c4016t.values = true := by
  decide +kernel
noncomputable def c4016 : VerifiedNonhalting4 := ⟨c4016M,
  GhostNGram.check_neverHalts c4016M c4016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4016t_closed)⟩
noncomputable def c4017M : Machine 4 := unpackMachine4 21823011217
noncomputable def c4017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfe3fcbc3efff83fd0cc80c100c03f00f04cf2
noncomputable def c4017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4017t⟩
theorem c4017t_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017t.values = true := by
  decide +kernel
noncomputable def c4017 : VerifiedNonhalting4 := ⟨c4017M,
  GhostNGram.check_neverHalts c4017M c4017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4017t_closed)⟩
noncomputable def c4018M : Machine 4 := unpackMachine4 21823019217
noncomputable def c4018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff0fbcfefff833233c83c100c00c10ff4ff2
noncomputable def c4018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4018t⟩
theorem c4018t_closed : every (GhostNGram.checkLocal c4018M c4018S 1) c4018t.values = true := by
  decide +kernel
noncomputable def c4018 : VerifiedNonhalting4 := ⟨c4018M,
  GhostNGram.check_neverHalts c4018M c4018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4018t_closed)⟩
noncomputable def c4019M : Machine 4 := unpackMachine4 21823027217
noncomputable def c4019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe33fbcfefff8ff233c83f20ff403003043c10ccbc3e
noncomputable def c4019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4019t⟩
theorem c4019t_closed : every (GhostNGram.checkLocal c4019M c4019S 1) c4019t.values = true := by
  decide +kernel
noncomputable def c4019 : VerifiedNonhalting4 := ⟨c4019M,
  GhostNGram.check_neverHalts c4019M c4019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4019t_closed)⟩
noncomputable def c4020M : Machine 4 := unpackMachine4 22207035217
noncomputable def c4020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbf3ef3f83c33fc833233c80c100c03300ff7c3e
noncomputable def c4020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4020t⟩
theorem c4020t_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020t.values = true := by
  decide +kernel
noncomputable def c4020 : VerifiedNonhalting4 := ⟨c4020M,
  GhostNGram.check_neverHalts c4020M c4020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4020t_closed)⟩
noncomputable def c4021M : Machine 4 := unpackMachine4 22847035217
noncomputable def c4021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbc3ef3f83f333c83fd0cc80c100c03f00f04ff2
noncomputable def c4021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4021t⟩
theorem c4021t_closed : every (GhostNGram.checkLocal c4021M c4021S 1) c4021t.values = true := by
  decide +kernel
noncomputable def c4021 : VerifiedNonhalting4 := ⟨c4021M,
  GhostNGram.check_neverHalts c4021M c4021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4021t_closed)⟩
noncomputable def c4022M : Machine 4 := unpackMachine4 23166883337
noncomputable def c4022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3c333fc3fefcfbcfefff8ff20cc8cf20f300300cc00cc0307c3e
noncomputable def c4022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4022t⟩
theorem c4022t_closed : every (GhostNGram.checkLocal c4022M c4022S 1) c4022t.values = true := by
  decide +kernel
noncomputable def c4022 : VerifiedNonhalting4 := ⟨c4022M,
  GhostNGram.check_neverHalts c4022M c4022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4022t_closed)⟩
noncomputable def c4023M : Machine 4 := unpackMachine4 23166883537
noncomputable def c4023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3c333fc3fef0fbcfefff8cf20f043320ff00300fc00fc0304ff2
noncomputable def c4023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4023t⟩
theorem c4023t_closed : every (GhostNGram.checkLocal c4023M c4023S 1) c4023t.values = true := by
  decide +kernel
noncomputable def c4023 : VerifiedNonhalting4 := ⟨c4023M,
  GhostNGram.check_neverHalts c4023M c4023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4023t_closed)⟩
noncomputable def c4024M : Machine 4 := unpackMachine4 23230931217
noncomputable def c4024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3c333fc3fefcfbcfefff8ff20cc8cf203340300cc00c10f37c3e
noncomputable def c4024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4024t⟩
theorem c4024t_closed : every (GhostNGram.checkLocal c4024M c4024S 1) c4024t.values = true := by
  decide +kernel
noncomputable def c4024 : VerifiedNonhalting4 := ⟨c4024M,
  GhostNGram.check_neverHalts c4024M c4024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4024t_closed)⟩
noncomputable def c4025M : Machine 4 := unpackMachine4 23231011217
noncomputable def c4025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3c333fc3fef0fbcfefff8cf20ff43320f040300fc00c103f4ff2
noncomputable def c4025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4025t⟩
theorem c4025t_closed : every (GhostNGram.checkLocal c4025M c4025S 1) c4025t.values = true := by
  decide +kernel
noncomputable def c4025 : VerifiedNonhalting4 := ⟨c4025M,
  GhostNGram.check_neverHalts c4025M c4025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4025t_closed)⟩
noncomputable def c4026M : Machine 4 := unpackMachine4 23486883217
noncomputable def c4026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83c3f0f8cf23fc80c100c03300ccbf3e
noncomputable def c4026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4026t⟩
theorem c4026t_closed : every (GhostNGram.checkLocal c4026M c4026S 1) c4026t.values = true := by
  decide +kernel
noncomputable def c4026 : VerifiedNonhalting4 := ⟨c4026M,
  GhostNGram.check_neverHalts c4026M c4026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4026t_closed)⟩
noncomputable def c4027M : Machine 4 := unpackMachine4 23550883217
noncomputable def c4027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f23fc8cf23ccbf32f3c8c32f0c80c100c030100c8332
noncomputable def c4027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0f0ccff0ffc3fe3ff8cfef0fbf3ef3fbffe
noncomputable def c4027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4027tl c4027tr
noncomputable def c4027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4027t⟩
theorem c4027tl_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027tl.values = true := by
  decide +kernel
theorem c4027tr_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027tr.values = true := by
  decide +kernel
theorem c4027t_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4027tl c4027tr (by decide +kernel) c4027tl_closed c4027tr_closed
noncomputable def c4027 : VerifiedNonhalting4 := ⟨c4027M,
  GhostNGram.check_neverHalts c4027M c4027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4027t_closed)⟩
noncomputable def c4028M : Machine 4 := unpackMachine4 23806883297
noncomputable def c4028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8cf23fc80c100c0ccc3f30332
noncomputable def c4028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccffcfff03f0ffbffe0fcf0ff
noncomputable def c4028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4028tl c4028tr
noncomputable def c4028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4028t⟩
theorem c4028tl_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028tl.values = true := by
  decide +kernel
theorem c4028tr_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028tr.values = true := by
  decide +kernel
theorem c4028t_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4028tl c4028tr (by decide +kernel) c4028tl_closed c4028tr_closed
noncomputable def c4028 : VerifiedNonhalting4 := ⟨c4028M,
  GhostNGram.check_neverHalts c4028M c4028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4028t_closed)⟩
noncomputable def c4029M : Machine 4 := unpackMachine4 23806883337
noncomputable def c4029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3f333fc3fefcfbcfefff8ff20cc8cf23f300300c30ccc0307c3e
noncomputable def c4029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4029t⟩
theorem c4029t_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029t.values = true := by
  decide +kernel
noncomputable def c4029 : VerifiedNonhalting4 := ⟨c4029M,
  GhostNGram.check_neverHalts c4029M c4029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4029t_closed)⟩
noncomputable def c4030M : Machine 4 := unpackMachine4 23806883497
noncomputable def c4030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f83f23fcbc3e030433200c0cfc3ff0cf2
noncomputable def c4030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f0ff8ffefff8cff
noncomputable def c4030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4030tl c4030tr
noncomputable def c4030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4030t⟩
theorem c4030tl_closed : every (GhostNGram.checkLocal c4030M c4030S 1) c4030tl.values = true := by
  decide +kernel
theorem c4030tr_closed : every (GhostNGram.checkLocal c4030M c4030S 1) c4030tr.values = true := by
  decide +kernel
theorem c4030t_closed : every (GhostNGram.checkLocal c4030M c4030S 1) c4030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4030tl c4030tr (by decide +kernel) c4030tl_closed c4030tr_closed
noncomputable def c4030 : VerifiedNonhalting4 := ⟨c4030M,
  GhostNGram.check_neverHalts c4030M c4030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4030t_closed)⟩
noncomputable def c4031M : Machine 4 := unpackMachine4 23806883537
noncomputable def c4031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10f043fc00c03f033f0ffc
noncomputable def c4031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fc3fe3fcbc3ef3fbffe
noncomputable def c4031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4031tl c4031tr
noncomputable def c4031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4031t⟩
theorem c4031tl_closed : every (GhostNGram.checkLocal c4031M c4031S 1) c4031tl.values = true := by
  decide +kernel
theorem c4031tr_closed : every (GhostNGram.checkLocal c4031M c4031S 1) c4031tr.values = true := by
  decide +kernel
theorem c4031t_closed : every (GhostNGram.checkLocal c4031M c4031S 1) c4031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4031tl c4031tr (by decide +kernel) c4031tl_closed c4031tr_closed
noncomputable def c4031 : VerifiedNonhalting4 := ⟨c4031M,
  GhostNGram.check_neverHalts c4031M c4031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4031t_closed)⟩
noncomputable def c4032M : Machine 4 := unpackMachine4 24126883217
noncomputable def c4032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83f33fc833233c80c100c03f00f07c3e
noncomputable def c4032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4032t⟩
theorem c4032t_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032t.values = true := by
  decide +kernel
noncomputable def c4032 : VerifiedNonhalting4 := ⟨c4032M,
  GhostNGram.check_neverHalts c4032M c4032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4032t_closed)⟩
noncomputable def c4033M : Machine 4 := unpackMachine4 24190883217
noncomputable def c4033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffef3f83fe0fcccf23fc83c100c00c10ccbc3e
noncomputable def c4033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4033t⟩
theorem c4033t_closed : every (GhostNGram.checkLocal c4033M c4033S 1) c4033t.values = true := by
  decide +kernel
noncomputable def c4033 : VerifiedNonhalting4 := ⟨c4033M,
  GhostNGram.check_neverHalts c4033M c4033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4033t_closed)⟩
noncomputable def c4034M : Machine 4 := unpackMachine4 24446883337
noncomputable def c4034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffefcfbcfe0f0cff20cc8cf20f300300cc00cc0307c3e
noncomputable def c4034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4034t⟩
theorem c4034t_closed : every (GhostNGram.checkLocal c4034M c4034S 1) c4034t.values = true := by
  decide +kernel
noncomputable def c4034 : VerifiedNonhalting4 := ⟨c4034M,
  GhostNGram.check_neverHalts c4034M c4034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4034t_closed)⟩
noncomputable def c4035M : Machine 4 := unpackMachine4 24446883537
noncomputable def c4035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffef0fbcfe0f0ccf20f043320ff00300fc00fc0304ff2
noncomputable def c4035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4035t⟩
theorem c4035t_closed : every (GhostNGram.checkLocal c4035M c4035S 1) c4035t.values = true := by
  decide +kernel
noncomputable def c4035 : VerifiedNonhalting4 := ⟨c4035M,
  GhostNGram.check_neverHalts c4035M c4035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4035t_closed)⟩
noncomputable def c4036M : Machine 4 := unpackMachine4 24510931217
noncomputable def c4036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffefcfbcfe0f0cff20cc8cf203340300cc00c10f37c3e
noncomputable def c4036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4036t⟩
theorem c4036t_closed : every (GhostNGram.checkLocal c4036M c4036S 1) c4036t.values = true := by
  decide +kernel
noncomputable def c4036 : VerifiedNonhalting4 := ⟨c4036M,
  GhostNGram.check_neverHalts c4036M c4036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4036t_closed)⟩
noncomputable def c4037M : Machine 4 := unpackMachine4 24511011217
noncomputable def c4037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffef0fbcfe0f0ccf20ff43320f040300fc00c103f4ff2
noncomputable def c4037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4037t⟩
theorem c4037t_closed : every (GhostNGram.checkLocal c4037M c4037S 1) c4037t.values = true := by
  decide +kernel
noncomputable def c4037 : VerifiedNonhalting4 := ⟨c4037M,
  GhostNGram.check_neverHalts c4037M c4037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4037t_closed)⟩
noncomputable def c4038M : Machine 4 := unpackMachine4 24766883217
noncomputable def c4038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0fcfefff8cfff0f8cf23fc80c100c03300ccbf3e
noncomputable def c4038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4038t⟩
theorem c4038t_closed : every (GhostNGram.checkLocal c4038M c4038S 1) c4038t.values = true := by
  decide +kernel
noncomputable def c4038 : VerifiedNonhalting4 := ⟨c4038M,
  GhostNGram.check_neverHalts c4038M c4038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4038t_closed)⟩
noncomputable def c4039M : Machine 4 := unpackMachine4 24830883217
noncomputable def c4039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c83323ccbf3200c8c3200c03010307c32
noncomputable def c4039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff3fbffeffcbc3efcf83c3
noncomputable def c4039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4039tl c4039tr
noncomputable def c4039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4039t⟩
theorem c4039tl_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039tl.values = true := by
  decide +kernel
theorem c4039tr_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039tr.values = true := by
  decide +kernel
theorem c4039t_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4039tl c4039tr (by decide +kernel) c4039tl_closed c4039tr_closed
noncomputable def c4039 : VerifiedNonhalting4 := ⟨c4039M,
  GhostNGram.check_neverHalts c4039M c4039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4039t_closed)⟩
noncomputable def c4040M : Machine 4 := unpackMachine4 25086883337
noncomputable def c4040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffefcfbcfe0fccff20cc8cf23f300300c30ccc0307c3e
noncomputable def c4040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4040t⟩
theorem c4040t_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040t.values = true := by
  decide +kernel
noncomputable def c4040 : VerifiedNonhalting4 := ⟨c4040M,
  GhostNGram.check_neverHalts c4040M c4040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4040t_closed)⟩
noncomputable def c4041M : Machine 4 := unpackMachine4 25086883497
noncomputable def c4041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8cf23fc80c100c0cfc3ff0332
noncomputable def c4041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffff83f3f0ffcff
noncomputable def c4041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4041tl c4041tr
noncomputable def c4041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4041t⟩
theorem c4041tl_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041tl.values = true := by
  decide +kernel
theorem c4041tr_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041tr.values = true := by
  decide +kernel
theorem c4041t_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4041tl c4041tr (by decide +kernel) c4041tl_closed c4041tr_closed
noncomputable def c4041 : VerifiedNonhalting4 := ⟨c4041M,
  GhostNGram.check_neverHalts c4041M c4041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4041t_closed)⟩
noncomputable def c4042M : Machine 4 := unpackMachine4 25086883537
noncomputable def c4042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10f043fc00c03f033f0ffc
noncomputable def c4042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe3fcbc3ef3f83f3
noncomputable def c4042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4042tl c4042tr
noncomputable def c4042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4042t⟩
theorem c4042tl_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042tl.values = true := by
  decide +kernel
theorem c4042tr_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042tr.values = true := by
  decide +kernel
theorem c4042t_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4042tl c4042tr (by decide +kernel) c4042tl_closed c4042tr_closed
noncomputable def c4042 : VerifiedNonhalting4 := ⟨c4042M,
  GhostNGram.check_neverHalts c4042M c4042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4042t_closed)⟩
noncomputable def c4043M : Machine 4 := unpackMachine4 25406883217
noncomputable def c4043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcfcfefff8cff3fc833233c80c100c03f00f07c3e
noncomputable def c4043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4043t⟩
theorem c4043t_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043t.values = true := by
  decide +kernel
noncomputable def c4043 : VerifiedNonhalting4 := ⟨c4043M,
  GhostNGram.check_neverHalts c4043M c4043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4043t_closed)⟩
noncomputable def c4044M : Machine 4 := unpackMachine4 25470883217
noncomputable def c4044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3f3f3fbffe33fccf23fc83c100c00c10ccbc3e
noncomputable def c4044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4044t⟩
theorem c4044t_closed : every (GhostNGram.checkLocal c4044M c4044S 1) c4044t.values = true := by
  decide +kernel
noncomputable def c4044 : VerifiedNonhalting4 := ⟨c4044M,
  GhostNGram.check_neverHalts c4044M c4044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4044t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
