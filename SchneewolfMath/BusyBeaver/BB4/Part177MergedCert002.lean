import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part177
noncomputable def c2232M : Machine 4 := unpackMachine4 20524797297
noncomputable def c2232tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x371480f9a6c0152bbe69b0054aefd5d0dc52bbf574005480f9a6c000003f56c005480fd5d0000000006000002eef180000003e585371480fd5d0
noncomputable def c2232tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800048e000abbbd2393b8dfabba501520000e093b98000382000a7eaee953b89fabba50000000ca040005de328100007eaca04002dfabba5
noncomputable def c2232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3785123404396) c2232tll c2232tlr
noncomputable def c2232trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x548007df6dc52001f7da29d9fab8de2a777eae37a29ddfab8de4ee2bbf52b8054f577dbe8a76000267800280fd4ae4ee203f52b8a9d9fab8de
noncomputable def c2232trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9a7577ee78a69d5dfb9c0060007ee72a68001fb9e29a0007ee78a77d5df31ca9d8007ccf0001d5dde5c0028007ca72a77d5df31e29d8007ccf
noncomputable def c2232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3785197321718) c2232trl c2232trr
noncomputable def c2232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729473354142) c2232tl c2232tr
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5dfa03f7abbaeefbf567eac0038000), (unpackWindows 7 3 5 0x114eca9da771dc5202a40028000), c2232t⟩
theorem c2232tll_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232tll.values = true := by
  decide +kernel
theorem c2232tlr_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232tlr.values = true := by
  decide +kernel
theorem c2232tl_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3785123404396) c2232tll c2232tlr (by decide +kernel) c2232tll_closed c2232tlr_closed
theorem c2232trl_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232trl.values = true := by
  decide +kernel
theorem c2232trr_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232trr.values = true := by
  decide +kernel
theorem c2232tr_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3785197321718) c2232trl c2232trr (by decide +kernel) c2232trl_closed c2232trr_closed
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729473354142) c2232tl c2232tr (by decide +kernel) c2232tl_closed c2232tr_closed
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 20524645337
noncomputable def c2233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffffc8c3e3cfbc32fcc83cc00c033003c7cf2
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2233t⟩
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  decide +kernel
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 20524789357
noncomputable def c2234tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa9f9fb6cd50000bed8a04002afb6ca50000b88ca06bfa80fdb7c0000000ca040001fac281afebd5f6db0054f57db6c4febd5f6db000000fd6140000000060000075711800001d5f6cf13fa80fdb7c
noncomputable def c2234tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x54afabfc6000a03f56c80549fabfc62a7fd5f6ab8a9f80fdaaefd7e03f6abbf5ff57daae0001db65e58002800048e000bd5c523805480003822a7ebedb357f5fafb6cd5afea0000e0bf5f8000a9e
noncomputable def c2234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4354995875029) c2234tll c2234tlr
noncomputable def c2234trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x13fa9fabff64fea001ffdabfa8007ff62a76beda79bf5d9fb69e6001ebeda79bf5dafb69e6001e7eda7993b9f57d5daaee7d5f5768002f57d5da4ee603f576abb980fd5da03e7d5f5768a9d9fb69e6
noncomputable def c2234trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3f5f8007ed72a76beafb3ff5dafabecffd767eafb3c0079fabecf2a767eafb3c007afabecf0000beae25ebfaf6d9dfe00007eae25c054f6d9dfe4feabeaffdabfaafabff64febdb677f80028007ea7
noncomputable def c2234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3022213791734) c2234trl c2234trr
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66975684058) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x757d01fabed8fdb75715f567eac0038000), (unpackWindows 10 3 5 0x3f5f953ffd7654eebfaa7f5001e02a40028000), c2234t⟩
theorem c2234tll_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tll.values = true := by
  decide +kernel
theorem c2234tlr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tlr.values = true := by
  decide +kernel
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4354995875029) c2234tll c2234tlr (by decide +kernel) c2234tll_closed c2234tlr_closed
theorem c2234trl_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234trl.values = true := by
  decide +kernel
theorem c2234trr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234trr.values = true := by
  decide +kernel
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3022213791734) c2234trl c2234trr (by decide +kernel) c2234trl_closed c2234trr_closed
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66975684058) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 20588645377
noncomputable def c2235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0c333fcc3ef3cbff23cf833200cbc320f30030003030c03c7f32
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2235t⟩
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  decide +kernel
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 20716645377
noncomputable def c2236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcbcf23fcbf320cc8f3233c8c3203c43f13f300300fc03ccff33c32
noncomputable def c2236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff030c0fff3fcffe33fbcfe3cf8c3ef0f833efcfbffe
noncomputable def c2236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2236tl c2236tr
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2236t⟩
theorem c2236tl_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tl.values = true := by
  decide +kernel
theorem c2236tr_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tr.values = true := by
  decide +kernel
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2236tl c2236tr (by decide +kernel) c2236tl_closed c2236tr_closed
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 20780645377
noncomputable def c2237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f8ff2ffc8cf20ccbf32f3c83f1ff300f10f3003003c03f03f33c32
noncomputable def c2237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc03f0cffcfffffbcfe3ffbf3e0cf8f3e33f80c3
noncomputable def c2237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2237tl c2237tr
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2237t⟩
theorem c2237tl_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tl.values = true := by
  decide +kernel
theorem c2237tr_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tr.values = true := by
  decide +kernel
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2237tl c2237tr (by decide +kernel) c2237tl_closed c2237tr_closed
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 20908645377
noncomputable def c2238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfbff230f80c3fccbc320cc83cc00c033003c7cf2
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2238t⟩
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  decide +kernel
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 20972645377
noncomputable def c2239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2f3c8ff2fccbc320cc8cf203c7fcc0cc43cc00c03f03f303f1
noncomputable def c2239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0c333fc3ff3ff8cfef3f8f3ef0f833efcfbffe
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2239t⟩
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tl.values = true := by
  decide +kernel
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tr.values = true := by
  decide +kernel
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 21036645377
noncomputable def c2240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcf3effc8c3e030c332fcc80f100c03ccf0cbcf2
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2240t⟩
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  decide +kernel
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 21100645377
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff030ccff000cc3e3cf8303f3c8332fcc80f100c03ccf0cbff2
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 21228645377
noncomputable def c2242tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff30f0c00c03f030303cc
noncomputable def c2242tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf2f3c8f3230cbc320ccbf32
noncomputable def c2242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2242tll c2242tlr
noncomputable def c2242trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fbf3e33f833e00f8c3ef0f8f3e
noncomputable def c2242trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffff80f303ffcff
noncomputable def c2242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2242trl c2242trr
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2242t⟩
theorem c2242tll_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tll.values = true := by
  decide +kernel
theorem c2242tlr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tlr.values = true := by
  decide +kernel
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2242tll c2242tlr (by decide +kernel) c2242tll_closed c2242tlr_closed
theorem c2242trl_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242trl.values = true := by
  decide +kernel
theorem c2242trr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242trr.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2242trl c2242trr (by decide +kernel) c2242trl_closed c2242trr_closed
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 21356645377
noncomputable def c2243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcf3effc8c3e03cc332fcc80f100c03ccf0cbcf2
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2243t⟩
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  decide +kernel
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 21420645377
noncomputable def c2244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fc0f330f8f3e30ffcf20ccbf3203c403003303ccf0cbff2
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2244t⟩
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  decide +kernel
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 21548645377
noncomputable def c2245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff233c8332fccbcf20fc7fcc03c43cc00c03f03f33c32
noncomputable def c2245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0f333fc3ff3ff8cfef3f8f3ef0f833efcfbffe
noncomputable def c2245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2245tl c2245tr
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2245t⟩
theorem c2245tl_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tl.values = true := by
  decide +kernel
theorem c2245tr_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tr.values = true := by
  decide +kernel
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2245tl c2245tr (by decide +kernel) c2245tl_closed c2245tr_closed
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 21612645377
noncomputable def c2246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff233c8332fccbcf20fc7fcc03c43cc00c03f03f33c32
noncomputable def c2246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0f333fc3ff3ff8cfef3f8f3ef0f833efcfbffe
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2246t⟩
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tl.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tr.values = true := by
  decide +kernel
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 21676645377
noncomputable def c2247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff3cfbff230f80f3f3c8332fcc80f100c03ccf0c83f2
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2247t⟩
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  decide +kernel
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 21740645377
noncomputable def c2248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff03ccc3e3cf83f3f3c8332fcc80f100c03ccf0cbff2
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2248t⟩
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  decide +kernel
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 20588645397
noncomputable def c2249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2fccbcf20fc7fcc03c7c320f30cccf3303f000c00f00330fcc
noncomputable def c2249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccfffffbcfe3ffbf3ef0f8f3e33f8303
noncomputable def c2249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2249tl c2249tr
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2249t⟩
theorem c2249tl_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tl.values = true := by
  decide +kernel
theorem c2249tr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tr.values = true := by
  decide +kernel
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2249tl c2249tr (by decide +kernel) c2249tl_closed c2249tr_closed
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 20652645397
noncomputable def c2250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef3cbff2f0c80f10fc7f323f33ccc0f300cc00c00f03333fcc
noncomputable def c2250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcff0c0cffefff8cfe3cfbf3ef3f833f
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2250t⟩
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tl.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tr.values = true := by
  decide +kernel
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 20716645397
noncomputable def c2251tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c00f00333ccc
noncomputable def c2251tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83f2ffc80f20fc7c32fccbcf2
noncomputable def c2251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2251tll c2251tlr
noncomputable def c2251trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff83fe3ff8cfe3cfbf3e03fbcfe
noncomputable def c2251trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f0f0c33f3cfccff
noncomputable def c2251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c2251trl c2251trr
noncomputable def c2251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2251tl c2251tr
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2251t⟩
theorem c2251tll_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tll.values = true := by
  decide +kernel
theorem c2251tlr_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tlr.values = true := by
  decide +kernel
theorem c2251tl_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2251tll c2251tlr (by decide +kernel) c2251tll_closed c2251tlr_closed
theorem c2251trl_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251trl.values = true := by
  decide +kernel
theorem c2251trr_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251trr.values = true := by
  decide +kernel
theorem c2251tr_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c2251trl c2251trr (by decide +kernel) c2251trl_closed c2251trr_closed
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2251tl c2251tr (by decide +kernel) c2251tl_closed c2251tr_closed
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 20780645397
noncomputable def c2252tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c00f00fc0ccc
noncomputable def c2252tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcf20fc7c32fccbff2
noncomputable def c2252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2252tll c2252tlr
noncomputable def c2252trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c30f0fffe33fbcfe3ff8303
noncomputable def c2252trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c2252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c2252trl c2252trr
noncomputable def c2252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2252tl c2252tr
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2252t⟩
theorem c2252tll_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tll.values = true := by
  decide +kernel
theorem c2252tlr_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tlr.values = true := by
  decide +kernel
theorem c2252tl_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2252tll c2252tlr (by decide +kernel) c2252tll_closed c2252tlr_closed
theorem c2252trl_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252trl.values = true := by
  decide +kernel
theorem c2252trr_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252trr.values = true := by
  decide +kernel
theorem c2252tr_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c2252trl c2252trr (by decide +kernel) c2252trl_closed c2252trr_closed
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2252tl c2252tr (by decide +kernel) c2252tl_closed c2252tr_closed
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 20908645397
noncomputable def c2253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff30f8f3e0c0ff32f3c80f100c03ccf0cbff2
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2253t⟩
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  decide +kernel
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 20972645397
noncomputable def c2254tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f33ccc0f300cc00c00f00fc0ccc
noncomputable def c2254tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c8f32fcc8c3200c40f10fc7c32
noncomputable def c2254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2254tll c2254tlr
noncomputable def c2254trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffbcfe3ffbf3e30fbc3e3cf8cfe
noncomputable def c2254trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0ff0cfcf3ffcfccff
noncomputable def c2254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c2254trl c2254trr
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2254t⟩
theorem c2254tll_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tll.values = true := by
  decide +kernel
theorem c2254tlr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tlr.values = true := by
  decide +kernel
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2254tll c2254tlr (by decide +kernel) c2254tll_closed c2254tlr_closed
theorem c2254trl_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254trl.values = true := by
  decide +kernel
theorem c2254trr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254trr.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c2254trl c2254trr (by decide +kernel) c2254trl_closed c2254trr_closed
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 21036645397
noncomputable def c2255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff030ccff3cfbff230f8303fccbc320cc80f100c03cc00cbcf2
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2255t⟩
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  decide +kernel
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 21100645397
noncomputable def c2256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc00330f8f3e0c0ff32f3c80f100c03ccf0cbff2
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2256t⟩
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  decide +kernel
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 21292645397
noncomputable def c2257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcbf32f3c8ff133c43f1f0cbfcc0f30fcc333003003c00ccf3300f1
noncomputable def c2257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccfffffbcfe3ffbf3ef0f8f3e33f8333
noncomputable def c2257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2257tl c2257tr
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2257t⟩
theorem c2257tl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tl.values = true := by
  decide +kernel
theorem c2257tr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tr.values = true := by
  decide +kernel
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2257tl c2257tr (by decide +kernel) c2257tl_closed c2257tr_closed
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 21356645397
noncomputable def c2258tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f33ccc0f300cc00c00f00fc0ccc
noncomputable def c2258tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf23fcbf3203c43f1f0c8cf2
noncomputable def c2258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2258tll c2258tlr
noncomputable def c2258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff3cfff3ff3fc3333ffbffe33fbc3e3cfbf3ef3f833f
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2258t⟩
theorem c2258tll_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tll.values = true := by
  decide +kernel
theorem c2258tlr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tlr.values = true := by
  decide +kernel
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2258tll c2258tlr (by decide +kernel) c2258tll_closed c2258tlr_closed
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tr.values = true := by
  decide +kernel
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 21420645397
noncomputable def c2259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fbff230fbf320fc7c32f3cbfcc0f30fcc333003003c00ccf3300f1
noncomputable def c2259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33fcff30ccccf33ffbf3e33fbcfefffbc3f
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2259t⟩
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tl.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tr.values = true := by
  decide +kernel
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 21548645397
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef3cbff2f0c80f10fc7f323f33ccc0f300cc00c00f03333fcc
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcff0cccffefff8cfe3cfbf3ef3f833f
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 21612645397
noncomputable def c2261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff30f8f3e0ccff32f3c80f100c03ccf0cbff2
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2261t⟩
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  decide +kernel
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 21676645397
noncomputable def c2262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff3cfbff230f8333f3cbf3203c80f100c03ccf0c83f2
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2262t⟩
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  decide +kernel
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 21740645397
noncomputable def c2263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff03ccf3e0ccc3f3ffcbf32f3c80f100c03ccf0c8c3e
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2263t⟩
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  decide +kernel
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 20524709437
noncomputable def c2264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cbc3233c8ccd03c43f1f334ffcf3f03fcf0f0030f0c03f033f3ffc
noncomputable def c2264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcffefffbcff33f8f3efcfbc3effc8c3e0cfbcfe
noncomputable def c2264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2264tl c2264tr
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2264t⟩
theorem c2264tl_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tl.values = true := by
  decide +kernel
theorem c2264tr_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tr.values = true := by
  decide +kernel
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2264tl c2264tr (by decide +kernel) c2264tl_closed c2264tr_closed
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 20524717437
noncomputable def c2265tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c2265tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c43f13334ffc33f3cfc0ff3ffc
noncomputable def c2265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2265tll c2265tlr
noncomputable def c2265trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbc3e3cfbf3ef3cbff2ff37c32fcc8c3e
noncomputable def c2265trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f3ffbffe0cfff3f
noncomputable def c2265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2265trl c2265trr
noncomputable def c2265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2265tl c2265tr
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2265t⟩
theorem c2265tll_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tll.values = true := by
  decide +kernel
theorem c2265tlr_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tlr.values = true := by
  decide +kernel
theorem c2265tl_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2265tll c2265tlr (by decide +kernel) c2265tll_closed c2265tlr_closed
theorem c2265trl_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265trl.values = true := by
  decide +kernel
theorem c2265trr_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265trr.values = true := by
  decide +kernel
theorem c2265tr_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2265trl c2265trr (by decide +kernel) c2265trl_closed c2265trr_closed
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2265tl c2265tr (by decide +kernel) c2265tl_closed c2265tr_closed
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 20524789437
noncomputable def c2266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00f133f3cfc00c3c30f0f03fc
noncomputable def c2266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cff33fbcfef0c8c3ef0f83fe
noncomputable def c2266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2266tl c2266tr
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2266t⟩
theorem c2266tl_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tl.values = true := by
  decide +kernel
theorem c2266tr_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tr.values = true := by
  decide +kernel
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2266tl c2266tr (by decide +kernel) c2266tl_closed c2266tr_closed
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 20524797437
noncomputable def c2267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfd3ff3ffc03c4cfcf3f03f000c3c30f0f03fc
noncomputable def c2267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffcfe3ffbc3ef0c8c3e33fbffe
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2267t⟩
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tl.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tr.values = true := by
  decide +kernel
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 20524669457
noncomputable def c2268tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc0ff33fc3ff0ff000c03f0cfc3ff0
noncomputable def c2268tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f34ff1c3c43f1cfc7ff1
noncomputable def c2268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2268tll c2268tlr
noncomputable def c2268trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0f80fec3fb03eff34c32f0c8c3e
noncomputable def c2268trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffffe0ffb3fe3ff80ff
noncomputable def c2268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2268trl c2268trr
noncomputable def c2268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2268tl c2268tr
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2268t⟩
theorem c2268tll_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tll.values = true := by
  decide +kernel
theorem c2268tlr_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tlr.values = true := by
  decide +kernel
theorem c2268tl_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2268tll c2268tlr (by decide +kernel) c2268tll_closed c2268tlr_closed
theorem c2268trl_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268trl.values = true := by
  decide +kernel
theorem c2268trr_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268trr.values = true := by
  decide +kernel
theorem c2268tr_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2268trl c2268trr (by decide +kernel) c2268trl_closed c2268trr_closed
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2268tl c2268tr (by decide +kernel) c2268tl_closed c2268tr_closed
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 20524677457
noncomputable def c2269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcdf3343cd0fc7ffc03c4ccd0ff0ff0ffc3cf000c0cf00fc0ffc
noncomputable def c2269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff33fc0ffc3ffcfffffbcfe3ffbc3ef0c8c3e33fb03f
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2269t⟩
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tl.values = true := by
  decide +kernel
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tr.values = true := by
  decide +kernel
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 20524709457
noncomputable def c2270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff233cbcf2ff37ccd3f37c320fc7ffc03c43fc00c03f03ff0ccd
noncomputable def c2270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffffe33fc3fff3fbf3e33f833e30fbc3e3cf8ffe
noncomputable def c2270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2270tl c2270tr
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2270t⟩
theorem c2270tl_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tl.values = true := by
  decide +kernel
theorem c2270tr_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tr.values = true := by
  decide +kernel
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2270tl c2270tr (by decide +kernel) c2270tl_closed c2270tr_closed
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 20524717457
noncomputable def c2271tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f133f3cfc00c00f003f03fc
noncomputable def c2271tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323f37fcdf0c8ccdf034f0dfc37ccd
noncomputable def c2271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2271tll c2271tlr
noncomputable def c2271trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffe33fbcfe3ff8f3effc8c3ef0fbf3e
noncomputable def c2271trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f30ffc3f0cfff3f
noncomputable def c2271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c2271trl c2271trr
noncomputable def c2271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2271tl c2271tr
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2271t⟩
theorem c2271tll_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tll.values = true := by
  decide +kernel
theorem c2271tlr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tlr.values = true := by
  decide +kernel
theorem c2271tl_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2271tll c2271tlr (by decide +kernel) c2271tll_closed c2271tlr_closed
theorem c2271trl_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271trl.values = true := by
  decide +kernel
theorem c2271trr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271trr.values = true := by
  decide +kernel
theorem c2271tr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c2271trl c2271trr (by decide +kernel) c2271trl_closed c2271trr_closed
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2271tl c2271tr (by decide +kernel) c2271tl_closed c2271tr_closed
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 20524789457
noncomputable def c2272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f7ffc00c03fc3ff00f1
noncomputable def c2272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fef0f8cfef3f8ffe
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2272t⟩
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tl.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tr.values = true := by
  decide +kernel
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 20524797457
noncomputable def c2273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff43f133f7cfd3ff3ffc00c03f00ff00f1
noncomputable def c2273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff3f8ffe30fbc3e33fbffe
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2273t⟩
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tl.values = true := by
  decide +kernel
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tr.values = true := by
  decide +kernel
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 20524645477
noncomputable def c2274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0f8cfef3f80f1f0c8ffc00c03fcfff0c3e
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2274t⟩
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  decide +kernel
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 20524645497
noncomputable def c2275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f8cff03c40300ff3c32
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2275t⟩
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  decide +kernel
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 20524645537
noncomputable def c2276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33ffcfef0f8cfe3ffbc3203c43f13ff00300fc03fcfff0c3e
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2276t⟩
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  decide +kernel
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 20524709557
noncomputable def c2277tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2c775b25000a7dd6cb40004763281ecd758eebd0000000328100007db4a07b3580fbaf4015358eebd000000fb69400000000600000563b180015603eebd0055d63baf4
noncomputable def c2277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x280fb5b62a7a7dd6718abe800099e000b58ed2380006eb67969afa000267805480003825f660000e093d9c775b2d5f667dd6cb4002c775b2d5f671dd6cb4002800048e
noncomputable def c2277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1364087757613) c2277tll c2277tlr
noncomputable def c2277trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x17dc9f758da001f1dd63680079f758da4f6758ed7597d9d63b5d64f727dd636a6beeeb6cce4f6603ed758a9eeeb6cce2a7b1dd671a6bec7759c62afbbadb3397d980fb5d6
noncomputable def c2277trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2afbbac779e6beeeb1de72afa001f73e6be8007dcf2a7bbac779fb35eeb1eee000a001f69fb358007eee5f731dd63680558007eee0153bac7bb80006eb1dbf
noncomputable def c2277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1364935006426) c2277trl c2277trr
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2662510057926) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x158ec07dc7753eebbac40038000), (unpackWindows 10 3 5 0x26be957d2a7abecd3d9f66b015602a40028000), c2277t⟩
theorem c2277tll_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tll.values = true := by
  decide +kernel
theorem c2277tlr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tlr.values = true := by
  decide +kernel
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1364087757613) c2277tll c2277tlr (by decide +kernel) c2277tll_closed c2277tlr_closed
theorem c2277trl_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277trl.values = true := by
  decide +kernel
theorem c2277trr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277trr.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1364935006426) c2277trl c2277trr (by decide +kernel) c2277trl_closed c2277trr_closed
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2662510057926) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 20524789557
noncomputable def c2278tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa7dd6eb4000000328100007db4a05f1580fbaf40000000060000000fb694015603eebd331580fbaf4
noncomputable def c2278tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8afa00026780006eb77962afa00026797d980003827e627dd6eb73989f75bad01520000e08002800048e
noncomputable def c2278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66739198893) c2278tll c2278tlr
noncomputable def c2278trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e7dd6379f9880fb5d6ce6203ed75b39ceeb7cc6001fbadf3180fceeb7cc67e73badf3180f880fb5d6
noncomputable def c2278trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8afa001f73c0028007da72afa001f73df158007eee7e727dd637b39c9f758de0156001fbbb3158007eee
noncomputable def c2278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67812939998) c2278trl c2278trr
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672118198) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1f67dd40038000), (unpackWindows 14 3 5 0x22be957dce72fce40fce7317e6207c4007e62b7c5602ac0028000), c2278t⟩
theorem c2278tll_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278tll.values = true := by
  decide +kernel
theorem c2278tlr_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278tlr.values = true := by
  decide +kernel
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66739198893) c2278tll c2278tlr (by decide +kernel) c2278tll_closed c2278tlr_closed
theorem c2278trl_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278trl.values = true := by
  decide +kernel
theorem c2278trr_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278trr.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67812939998) c2278trl c2278trr (by decide +kernel) c2278trl_closed c2278trr_closed
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672118198) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 20524797557
noncomputable def c2279tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5de328100007cb4a04055d6f9aecdc575be6bb00000003281015603e6bb371580f9aec0000000060000056ef180000003e5a50054d6f9aec
noncomputable def c2279tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb5bbd23805480003825ee60000e08002800048e000b7cd6eb53b8df35bad000a7cd6eb53b89f35bad5ee27cd6eb57b8df35bad
noncomputable def c2279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770923429) c2279tll c2279tlr
noncomputable def c2279trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a777cd63797b8d6f95d62a767cd637a2bd9f358de4ee203e57597b880f95d68af6000267800280f95b601539adf6f93b8d6f95d6
noncomputable def c2279trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8af6001f33cabde6b7cc78af79adf31cabd8007ccf00019adde5c0028007ca70156001f79b7158007de6dc579adf798a9de6b7cc7
noncomputable def c2279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2387430562014) c2279trl c2279trr
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 738063288734) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xadf203e735bdf353e6b5bbc0038000), (unpackWindows 10 3 5 0x22bd957b2a76bdc53b8ee2b015602a40028000), c2279t⟩
theorem c2279tll_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tll.values = true := by
  decide +kernel
theorem c2279tlr_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tlr.values = true := by
  decide +kernel
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770923429) c2279tll c2279tlr (by decide +kernel) c2279tll_closed c2279tlr_closed
theorem c2279trl_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279trl.values = true := by
  decide +kernel
theorem c2279trr_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279trr.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2387430562014) c2279trl c2279trr (by decide +kernel) c2279trl_closed c2279trr_closed
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 738063288734) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 20588645577
noncomputable def c2280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8c3e0f0c0f100c00fc0ff3c32
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2280t⟩
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  decide +kernel
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 20716645577
noncomputable def c2281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef0c83f230fbffc00c03fc3ff00f1
noncomputable def c2281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3c333fcffe33fbcfe0ffbffe
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2281t⟩
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tl.values = true := by
  decide +kernel
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tr.values = true := by
  decide +kernel
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 20780645577
noncomputable def c2282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83f1f0c83f23ff3ffc00c03f00ff00f1
noncomputable def c2282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0ff33ffcff3ffbffe33fbcfe0ff83c3
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2282t⟩
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tl.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tr.values = true := by
  decide +kernel
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 20908645577
noncomputable def c2283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfbff230f83c3f3cbc32fcc83fc00c033003c43f2
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2283t⟩
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  decide +kernel
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 20972645577
noncomputable def c2284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf20fc80f10fc7c323ff3ffc00c03f00ff0331
noncomputable def c2284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cff0fffffe0f0ccfff3f83fe30fbc3e33f8ffe
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2284t⟩
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tl.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tr.values = true := by
  decide +kernel
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 21036645577
noncomputable def c2285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0f0ccff3cfbff230f80c3f3c8332fcc80f100c03fcf0c83f2
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2285t⟩
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  decide +kernel
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 21100645577
noncomputable def c2286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0f0ccff000cc3e3cf83030fcbf32f3c80f100c03fcf0cbff2
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2286t⟩
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  decide +kernel
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 21228645577
noncomputable def c2287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c7c320fc8ffc00c0cfc0ff3ffc
noncomputable def c2287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3f333fcffe33fbcfe0ffbffe
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2287t⟩
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tl.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tr.values = true := by
  decide +kernel
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 21356645577
noncomputable def c2288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbc320fcbffc00c03fc3ff00f1
noncomputable def c2288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3f333fcffe33fbcfe0ffbffe
noncomputable def c2288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2288tl c2288tr
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2288t⟩
theorem c2288tl_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tl.values = true := by
  decide +kernel
theorem c2288tr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tr.values = true := by
  decide +kernel
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2288tl c2288tr (by decide +kernel) c2288tl_closed c2288tr_closed
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 21420645577
noncomputable def c2289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30f83f333ffc3200c03fc03c43f2
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2289t⟩
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  decide +kernel
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 21548645577
noncomputable def c2290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f1f0c8ffc00c03f00ff3ffc
noncomputable def c2290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff83f333fc3fef0f8cfef3f8ffe
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2290t⟩
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  decide +kernel
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 21612645577
noncomputable def c2291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0fc7c320fcbffc00c03fc3ff00f1
noncomputable def c2291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3f333fcffe33fbcfe0ffbffe
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2291t⟩
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tl.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tr.values = true := by
  decide +kernel
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 21676645577
noncomputable def c2292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e0fcfc3200c03fc03c43f2
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2292t⟩
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  decide +kernel
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 21740645577
noncomputable def c2293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e0fcfc3200c03fc03c43f2
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2293t⟩
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  decide +kernel
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 20588645597
noncomputable def c2294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e0f0c0f100c00fc0ff3c32
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2294t⟩
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  decide +kernel
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 20716645597
noncomputable def c2295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03f83f1f0c8c3e3ff3ffc00c03f00ff00f1
noncomputable def c2295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffff83c3f3f83fe3ff8cff
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2295t⟩
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tl.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tr.values = true := by
  decide +kernel
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 20780645597
noncomputable def c2296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83f1f0c8c3e3ff3ffc00c03f00ff00f1
noncomputable def c2296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0f0c0fff3f8ffefff8cff
noncomputable def c2296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2296tl c2296tr
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2296t⟩
theorem c2296tl_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tl.values = true := by
  decide +kernel
theorem c2296tr_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tr.values = true := by
  decide +kernel
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2296tl c2296tr (by decide +kernel) c2296tl_closed c2296tr_closed
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 20908645597
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcf3effc8c3e0f0fc32fcc83fc00c033003c7cf2
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 20972645597
noncomputable def c2298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc80f10fc7c323ff3ffc00c03f00ff0331
noncomputable def c2298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3ffbffef0f8cfef3f83c3
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2298t⟩
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tl.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tr.values = true := by
  decide +kernel
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 21036645597
noncomputable def c2299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff030cc3e3cf83c3f3c8332fcc80f100c03fcf0cbff2
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2299t⟩
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  decide +kernel
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 21100645597
noncomputable def c2300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0c0cf3e000c3c3ffcbf32f3c80f100c03fcf0c8c3e
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2300t⟩
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  decide +kernel
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 21228645597
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80f10fc7c320ff0ffc00c03f033f3ffc
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffff83f333fbcfe3ff8cff
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 21356645597
noncomputable def c2302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83f1f0c8c3e3ff3ffc00c03f00ff00f1
noncomputable def c2302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f3f3f8ffefff8cff
noncomputable def c2302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2302tl c2302tr
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2302t⟩
theorem c2302tl_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tl.values = true := by
  decide +kernel
theorem c2302tr_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tr.values = true := by
  decide +kernel
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2302tl c2302tr (by decide +kernel) c2302tl_closed c2302tr_closed
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 21420645597
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333ffc3200c03fc03c4c3e
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 21548645597
noncomputable def c2304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83f1f0c8c3e3ff3ffc00c03f00ff00f1
noncomputable def c2304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f3f3f8ffefff8cff
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2304t⟩
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tl.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tr.values = true := by
  decide +kernel
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 21612645597
noncomputable def c2305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83f1f0c8c3e3ff3ffc00c03f00ff00f1
noncomputable def c2305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f3f3f8ffefff8cff
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2305t⟩
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tl.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tr.values = true := by
  decide +kernel
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 21676645597
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e0fcfc3200c03fc03c43f2
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 21740645597
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30f83f303c40300ff3c32
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 21804653277
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd3fc7ff10f370f10fc70cc00c00cc03c73f1
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcfe03ff0ff30fbc3e30cbc3200f8cfe
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 21804653297
noncomputable def c2309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e00fc3cd00c00cc03c7c32
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2309t⟩
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  decide +kernel
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 21804693217
noncomputable def c2310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffffc8c3e3cfbc32fcc80f100c03300f37cf2
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2310t⟩
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  decide +kernel
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 22188709217
noncomputable def c2311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfbff230f80c3fccbc320cc80f100c03300f37cf2
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2311t⟩
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  decide +kernel
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 22828709217
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff233c8332fccbcf2ff343cd3f340f100c03f00fc7c32
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0f333fc3ff3ff8cfef3f8f3ef0f833efcfbffe
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 22188717217
noncomputable def c2313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff30f8f3e0c0ff32f3c83cd00c00f1f0cbff2
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2313t⟩
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  decide +kernel
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 22828717217
noncomputable def c2314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef3cbff2f0c8fcdff37f32f3340cd33340f100c00f00fc43cd
noncomputable def c2314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcff0cccffefff8cfe3cfbf3ef3f833f
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2314t⟩
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tl.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tr.values = true := by
  decide +kernel
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 21804733277
noncomputable def c2315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd3fc7ff10ff70f10fc7ccc00c0ccc03c73f1
noncomputable def c2315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcfe03ff0ff30fbc3e30cbc32c0f8cfe
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2315t⟩
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tl.values = true := by
  decide +kernel
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tr.values = true := by
  decide +kernel
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 21804733297
noncomputable def c2316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc0fccff30fbffdf0cbc3e0ff4cf1f3c7ccc00c0ccc03c4ffd
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2316t⟩
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  decide +kernel
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 21804773377
noncomputable def c2317tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf9695000155e5a55fb8af3593c0000000ca0400065a328101527cd64f1fb89f3593c000000006000001f2d1800000bcb4600054af3593c
noncomputable def c2317tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22fd800089e000b9acae980029f2d48e000abcb52392fd800089e01520000e09fb88000382dc5e03e6bb4a97d579aeddc5f55e6bb4002800048e
noncomputable def c2317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727863761645) c2317tll c2317tlr
noncomputable def c2317trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5baf355ca7eeebcd572a2fde6b2bc6016e7cd5729fbb9f355ca015203e5ed8054d5797b68bf67cd62b92fdaf358ae8bf6bcd62b92fde6b2bc6
noncomputable def c2317trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12fde6abcdf8bf79aaf37d2fd8007cc78bf6001f31c002e6abcdf2a5f9aaf79b717e6abde67ee355e5f58a978007de6dc5e001f7980028007ca7
noncomputable def c2317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2179831142358) c2317trl c2317trr
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1305031694510) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x557901f2bcd4f9aaf2d3e5b9aac0038000), (unpackWindows 8 3 5 0x8bf697edfb8ee2f2a5e02a40028000), c2317t⟩
theorem c2317tll_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tll.values = true := by
  decide +kernel
theorem c2317tlr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tlr.values = true := by
  decide +kernel
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727863761645) c2317tll c2317tlr (by decide +kernel) c2317tll_closed c2317tlr_closed
theorem c2317trl_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317trl.values = true := by
  decide +kernel
theorem c2317trr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317trr.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2179831142358) c2317trl c2317trr (by decide +kernel) c2317trl_closed c2317trr_closed
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1305031694510) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 21804773397
noncomputable def c2318tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x54d337a44000b4cde8900549f37a448ee67cde910000532d180000000006000001f2d1800000bcb4600002af37a24
noncomputable def c2318tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5d796950001968ca040005e8f281000003e5a5671dd337a4c4c76bcde93271daf37a4c4c774cde9300000003281
noncomputable def c2318tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2455063722564) c2318tlll c2318tllr
noncomputable def c2318tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x548000382dce203e6fb4a98de99beddce37a66fb63b9de99bc5015375e6f163b9dd79bc501537a66f14a9880f9bed
noncomputable def c2318tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9c767cde6ba71d800099e4c767cde6b8002d32d48e000a00012380029f2d48e000abcb523931d800099e
noncomputable def c2318tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2454976463746) c2318tlrl c2318tlrr
noncomputable def c2318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99194517) c2318tll c2318tlr
noncomputable def c2318trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x131d9f375d201537a662d8002e6f4dbe01767cdd74805480f98b69c76bcde6b931dd3379ae9c774cde6b8054dd798b6
noncomputable def c2318trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8ee775e637a71dd3375d28ee603e637805dd3375d20176bcdd74931daf375d29c76bcdd74931dd3375d2
noncomputable def c2318trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2688011171282) c2318trll c2318trlr
noncomputable def c2318trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e6f4ca7dce39bd379800066f4797000a001f29f738e6ebde62a62001f79b7388007de62a639baf798a98e6f4de6
noncomputable def c2318trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdce39bd33bf738e6ebcef2a639bd33bc002e6ebcef9c76001f33d31de6f4ccf9c779bd333ca98e6ebcef
noncomputable def c2318trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1313588935887) c2318trrl c2318trrr
noncomputable def c2318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2455075657950) c2318trl c2318trr
noncomputable def c2318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1313638414766) c2318tl c2318tr
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5e99baf203e699baf373e6f9bd2996af2d3e5b9bac0038000), (unpackWindows 8 3 5 0x9c7698ee3b9ee712a6202a40028000), c2318t⟩
theorem c2318tlll_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tlll.values = true := by
  decide +kernel
theorem c2318tllr_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tllr.values = true := by
  decide +kernel
theorem c2318tll_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2455063722564) c2318tlll c2318tllr (by decide +kernel) c2318tlll_closed c2318tllr_closed
theorem c2318tlrl_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tlrl.values = true := by
  decide +kernel
theorem c2318tlrr_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tlrr.values = true := by
  decide +kernel
theorem c2318tlr_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2454976463746) c2318tlrl c2318tlrr (by decide +kernel) c2318tlrl_closed c2318tlrr_closed
theorem c2318tl_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99194517) c2318tll c2318tlr (by decide +kernel) c2318tll_closed c2318tlr_closed
theorem c2318trll_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318trll.values = true := by
  decide +kernel
theorem c2318trlr_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318trlr.values = true := by
  decide +kernel
theorem c2318trl_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2688011171282) c2318trll c2318trlr (by decide +kernel) c2318trll_closed c2318trlr_closed
theorem c2318trrl_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318trrl.values = true := by
  decide +kernel
theorem c2318trrr_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318trrr.values = true := by
  decide +kernel
theorem c2318trr_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1313588935887) c2318trrl c2318trrr (by decide +kernel) c2318trrl_closed c2318trrr_closed
theorem c2318tr_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2455075657950) c2318trl c2318trr (by decide +kernel) c2318trl_closed c2318trr_closed
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1313638414766) c2318tl c2318tr (by decide +kernel) c2318tl_closed c2318tr_closed
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 21804773577
noncomputable def c2319tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12fd800089e000a00012380029f2d48e01520000e08a9780f9aedbade03e6bb5fb880003820001968ca06f759f359bc0000000ca040549f359bc000000006000001f2d1802dd67cd66f000000f9695
noncomputable def c2319tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x16fd8007cc7000a001f29d2fd8007cc72a5e001f798b7580f97d6bdd603e5f5aeb78007de62dee7cd573805480f97b6016e7cd5738b7be6b3bae000b9acee9805be6b3baebdef9aceebaf7b9f355ce
noncomputable def c2319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1579876878494) c2319tl c2319tr
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf93e6a7cb40038000), (unpackWindows 12 3 5 0x5bf697eef7b96f7016f75bca97deeb2dd602a40028000), c2319t⟩
theorem c2319tl_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tl.values = true := by
  decide +kernel
theorem c2319tr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tr.values = true := by
  decide +kernel
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1579876878494) c2319tl c2319tr (by decide +kernel) c2319tl_closed c2319tr_closed
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 21804773597
noncomputable def c2320tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3dda55f95cef59bc0000000ca040005da328101527bd66f1f959ef59bc000000006000001eed18000013bb4600054cef59bc
noncomputable def c2320tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ceed48e7e620000e08002800048e000a7bb523b2b7d677ae52a5e03deb972b780f7ae52a5f59deb940548000382
noncomputable def c2320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90666645) c2320tll c2320tlr
noncomputable def c2320trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f95d6777d64bf33bd57396fccef55ce7e5603ddf592fc9ef55ce5bf2000227805480f77b6015359dded96fc9ef55ce
noncomputable def c2320trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16fc8007bc74bf37aceebd6fcdeb3baf4bf2001ef1c0028007ba7cade001f378a97deb3cdecadf7acf378002deb3ba7
noncomputable def c2320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727862770910) c2320trl c2320trr
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1304730536094) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x567701ef3bd4f7adeb39dda7bb40038000), (unpackWindows 8 3 5 0x5bf297e72b7952f7e5602a40028000), c2320t⟩
theorem c2320tll_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tll.values = true := by
  decide +kernel
theorem c2320tlr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tlr.values = true := by
  decide +kernel
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90666645) c2320tll c2320tlr (by decide +kernel) c2320tll_closed c2320tlr_closed
theorem c2320trl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320trl.values = true := by
  decide +kernel
theorem c2320trr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320trr.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727862770910) c2320trl c2320trr (by decide +kernel) c2320trl_closed c2320trr_closed
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1304730536094) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 22188789217
noncomputable def c2321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfbff230f83c3f3cbc32fcc80f100c03300ff43f2
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2321t⟩
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  decide +kernel
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 22828789217
noncomputable def c2322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23ff7ffdf0c83f100c03f003c43fd
noncomputable def c2322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff83f333fc3fef0f8cfef3f8ffe
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2322t⟩
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tl.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tr.values = true := by
  decide +kernel
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 22188797217
noncomputable def c2323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcf3effc8c3e0f0fc32fcc80f100c03300ff7cf2
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2323t⟩
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  decide +kernel
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 22828797217
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbffdf0c8c3e0fc43fd00c03f003c4ffd
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f3f3f8ffefff8cff
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 23084645217
noncomputable def c2325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc3e33fbc3200c00f130fbcfe
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2325t⟩
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  decide +kernel
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 24428645337
noncomputable def c2326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3cfbff230f83c3fcc80f1f0c80cc00c03300f33cf2
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2326t⟩
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  decide +kernel
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 24428645537
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0fc7c3230f83fc00c03f003f00f1
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3c3f3f8ffefff8cff
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 24492693217
noncomputable def c2328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3cfbff230f83c3fcc83cdf0c80f100c03300337cf2
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2328t⟩
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  decide +kernel
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 24492773217
noncomputable def c2329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0ff7c3230f83f100c03f003c40fd
noncomputable def c2329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3c3f3f8ffefff8cff
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2329t⟩
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tl.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tr.values = true := by
  decide +kernel
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 24748645217
noncomputable def c2330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3c330f8f3e33fff32f3c80f100c0330f0cbff2
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2330t⟩
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  decide +kernel
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 24812645217
noncomputable def c2331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e0f0ccfff0c8cf200c033103c4ff2
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2331t⟩
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  decide +kernel
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 25068645337
noncomputable def c2332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3cfbff230f83f3fcc80f1f0c8ccc00c030c3f33cf2
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2332t⟩
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  decide +kernel
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 25068645497
noncomputable def c2333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffc3230f8ffc00c0cfc03c43f3
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2333t⟩
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  decide +kernel
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 25068645537
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83f1f0c8c3e0ff0ffc00c03f033f00f1
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f3f3f8ffefff8cff
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 25388645217
noncomputable def c2335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c3ef0f83f100c03f003c7c32
noncomputable def c2335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3ffbffe0fcfcff
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2335t⟩
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tl.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tr.values = true := by
  decide +kernel
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 25452645217
noncomputable def c2336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffff83f3f3ffcfef0f8cfef0c803003c43f130f8ffe
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2336t⟩
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  decide +kernel
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part177
