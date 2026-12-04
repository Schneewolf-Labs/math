import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c257M : Machine 4 := unpackMachine4 2047047287
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfe33cbcf203c8c31f0c70f200c4cccf3300cc0003000c333031
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cc0ff03f3cf003cff3ffcc3f333fbcfecfcf00f
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 2047047327
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03f8f3103c83f300c430c33333000003000c300c31
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 2047047367
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313c30ccc00c70c00003000cc00c0c
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3f3303c0fe03c803e0cf80f3
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 2047047387
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cc0f0c3c0fe3cc40f20fccc3133300310300000c003300c300331
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 2047047487
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf203c8c31f0c70f200c4cfcf3f00fc0003000c3f3031
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf303fc0fcf3f3f33fcfcfec3f8cfe0fcfff3
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 2047047527
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffccf00cfc0ff30c00003000cc003c0
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3f3303c0f230c43313cc40fe
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 2111063207
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc33400f2f003430cd3c3343031cc0c4003100000c000c00c4c00d
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fcc03f33f33cfcff3f3f03f803f3f03c800fe303f833f3
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 2) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 2111103207
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03f8ccd03c83f33cc403130c73000003000c30030d
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 2111111207
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d30c4f3130370c00003000cc00031
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3f3303c0fe03c803e0cf80f3
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 2111119207
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cc0f0c3c0fe33340f20fcc33100c4c310300000c003300c300f31
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 2111191207
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3303c0f203f83fe30c4cfd000300000c4ffd
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 2175047327
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0f3c3ccfe03c80fe0fccc310330031cc00000c000300c300f31
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 2175047527
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c40fc0ff0031c3003c00003000cc033c0
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fccc0f3c3ccfe3cc40f203f8ffe
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 2239047247
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c800fecc0c400f2303c80031c00c4c00c00000c000f00303031
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c300fcc03c30cfccfccf3f3f03f803f30cfcff3f3
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 2239047447
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfe0c0c73031003cbc03c00000c000300f00031
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0c03c30cf3c33cf3f3f03f803f30cfcff3f3
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 2367047207
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0fccc0f03c83313cc40fe00c43c0cf033000003000c300c31
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 2431047227
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf4d5e3dc5c7d34057717312d5e3dc5cc4b4057717358947b7d44d3e91edf510f4d015dc5cd624aedf5135890000528d3e800014a007a2bb7d240000000040007a000050801e91edf4934fa2bb7d44
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x25a7f6f1ed1a69e002bb44003f6f1ed1000e002bb465ac76f16c9a6b1dbc5b265a7800aed196b00029b2400000022810001dba4a065ac76f197496b0002a5d29ac000a974a6b1dbc65d29ac000a6c9
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2151072128092) c273tll c273tlr
noncomputable def c273trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf4d5e2d7e27d340535f8b12d5e2d7e2c4b40535f88f4d5e3dbbe7d3578f6ef8f4d014d7e27d340576efb12d015dbbe3d340576ef8000015db9e00000114e080005d25382000178f6e7b12d5e3dbbe
noncomputable def c273trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e91ede3af4fa47b78ebd3e8aede3af5892bb78eb01e8aede3af58947b78eb969fdbc68de5a7800aa37a69e002a8dc0038002a170000aedd20c00047b7483000fdba685e9a7f6f1a37
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2151072061410) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2862586207953) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5e3d02bb1edd5dbf6f10015dba40010000), (unpackWindows 12 3 5 0x7d347a6b12d535896b1a7d007a6b12a69f2d3c0038000), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2151072128092) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trl.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trr.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2151072061410) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2862586207953) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 2431047267
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff2c00f83ff10cfc40ff1003c8cfcc000c4c0cc00000c00030f303031
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf03fcccff30c03cc0f300fcc0ffec03fb03fec3ff8c3f3
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 2431047287
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x114e080005525382c7640025f8658b000d7c1000e002b727bd900097e100000008a071d90000c34962c002a1b3bd90000c2400000000400079000050801e4add70900006ea9281
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x258e800d93f3cb0056ed5f1de800993f000fbaa645f16800006abef7a00264ffb2c00004830000add520fbde812feca963a04bfb2b1de812feca3cb006bfb680038002917
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1424030) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2b6add4006800add5200240010000), (unpackWindows 10 3 5 0x3bdee3bd963a796258b77b2c76403c80038000), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1424030) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 2431047347
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc730cc3333ccc3033c00003000cc0300c
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf0fc80fe3cc43f103c83f3
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 2431047547
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c4c3133c70fc0003000c0f33fc
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3fe03c83f203f83f3
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 2431047567
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf20fc4c31f0c40f2cff30fc0ff303c000300003f0031
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccff03cccf0f3fcfe0fcc0fe3fcbff233f8c0f
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 2559047207
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe0fccc31000300000c40f2
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 3909447327
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330030c03c00ce300c800f23033800310c0c4000c00000c000c00333031
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 3909447527
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3331cc0c40331000c4033cc0cf03031000f00cc03330000c000000c00030303003c
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03ccccecc00f300f30338ccf200338c0f2300c800f2033c80cce
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 3912695207
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330030c03c00ce300c800f23033b303100034003100000c0000c0c7000d
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 3912775207
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33d000f7003d0ccc7303100cc73331000c40cc03330000c000000c000303003031
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03ccccecc00f300f30338ccf200338c0f2300c800f2033c80cce
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197437) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197437) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 3912783207
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc40f1c3c4cf1c0c4c31000300000c7c31
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c83fdcff7032c0f40fd3fc7ff100f70fd
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef33b00e033b0cecfc8ff233cbcf20fcbff2
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf300cc0fcf38fceff3bc0f
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 3925463207
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x114e08077000068a00242cd17a4117669a95d745d9a6a5762e90b345e93b9a000b284000000228100019a6a4740038b34d3800000000401cd400001008bae2cd34e2ee68002ca1
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22e88b3472f8bae0009d9c00380027173b9a000100eee6800040300222cd1cbdd17668b8ca045c0166f48000668b8ca01dc01668d9d770059a36045d9a2e329d170059bd2
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2024808646282) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xb22cd00010000), (unpackWindows 11 3 5 0x1175e2e8801175dce8b811700eebb9a77340038000), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2024808646282) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 3925479207
noncomputable def c286tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8a04000669a91d04980166d416e88b34d388ba22cd34e1d260059b5000222cd34e16e58b34d388b962cd34e00038b34d3800000000401cb400001003b962cd34e0ee88b34d38
noncomputable def c286tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x77669a94572dd9a6a5162e90b36cb13ba42cdb2c56e90b36cb100019a6a514117669a92d745d9a6a4b4077669a92d5b96000b2862e58002ca172dd9a6a4b40090b36cb1
noncomputable def c286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023678622881) c286tll c286tlr
noncomputable def c286trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11766d98ca745d9b6632807766d98ca745c01668b800066d98ca72dd9b663280770059a2e72dc01668b8077000058a745d9a6a514000004538272dc00016281170059a2e
noncomputable def c286trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16e90b3466b8ba42cd19ac0090b3466b5ba22cd9d9e2e88b367673ba42cd19ae2e5800276700222cd9d9d6e58000403745c0165768ee58000403000e0009c5cee88b36767
noncomputable def c286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74893858266) c286trl c286trr
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75001080133) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x59166c2cd00010000), (unpackWindows 17 3 5 0x45d25ba4774800945d15ba27744008ba2e045ce5b807745cb5b96772c0038000), c286t⟩
theorem c286tll_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tll.values = true := by
  decide +kernel
theorem c286tlr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tlr.values = true := by
  decide +kernel
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023678622881) c286tll c286tlr (by decide +kernel) c286tll_closed c286tlr_closed
theorem c286trl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286trl.values = true := by
  decide +kernel
theorem c286trr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286trr.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74893858266) c286trl c286trr (by decide +kernel) c286trl_closed c286trr_closed
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75001080133) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 3925495207
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5e9891d3b9a000ae85cd82af456000000008a040006242281000e2bd30e0003aaf4c3800000000401cd4000010000014c48401cd80af4560
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b9b7a6212cee68000403000e0009c5c003e24271701dd4c49a280770057a3600000114e08000484538201dc0001a280775157a36
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024046181313) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f4c515700aeabd057a5312bd1589080010000), (unpackWindows 4 3 5 0x1dc77340038000), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024046181313) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 3925503207
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xee58002ca13ba22cdb2c4000000228100014d48a04000669a91d000f6cd34e1d160059b5000000000401cb40000100000e2cd34e1d1666d9b50
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xee88b3466b3ba36cd19acee58000403000e0009c5c003d35271701dc01668b807766d9a4600000114e080006a4538201dc0001628077669a8ca
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024579562673) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x334d66d900b36cd859b5b3416694d480010000), (unpackWindows 5 3 5 0x1dd101dc772c0038000), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024579562673) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 3925519207
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x14d43284ee58b36cb100000008a04000669a91d3b96000b284004669a84872d80166d400038b34d3800000000401cb40000100000f6cd34e1cb666d9b50
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b962cd19acee5db3466b00014d4900c0038002717000f4d41d9c07766d9a2e01dd9a69708077000058a00000114e080006a1938201dc01668b8ee58000403
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023774256305) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x334d66d900b36cd859b5b3416694d400010000), (unpackWindows 4 3 5 0x1dc772c0038000), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023774256305) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 3925535207
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3800271701dc015e8d8ee6800040300000114e080005e8a8c500017a2a334077000068a00017a626740098af456000000008a040088af452800000000401cd40000100000e2bd30e0ee68002ba1
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xae2bd00010000), (unpackWindows 4 3 5 0x1dc77340038000), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 3925583207
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1595a2740003ad128100012b44a0400059d689d000f2b3acc00038ab2b30000000004018b40000100000eeb3acc00000002281
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf2b4585cec58000403000e000985c003bad161701d801564b807659d674600000114e080005a2538201d800016280765656746
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015088687777) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b2b59d600aa2aca568bad1959ceb380010000), (unpackWindows 4 3 5 0x1d8762c0038000), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015088687777) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 3928647207
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2303c83331cccc4c0320c0c7303100000c000000c40331
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f03338ccce333c800ce3033b3003
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 3931847247
noncomputable def c293tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f31c0c4c31f0c700ccc333000003000c300031
noncomputable def c293tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf23ccbf3203cbc320ccb03203c403230cb332
noncomputable def c293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c293tll c293tlr
noncomputable def c293trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33b0cecc38f0efc38c0ef03800e0fcb3f2c03830e
noncomputable def c293trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3cccf303fc0f3c3ff03330fc03f338c033c0fcc3
noncomputable def c293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c293trl c293trr
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293tll_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tll.values = true := by
  decide +kernel
theorem c293tlr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tlr.values = true := by
  decide +kernel
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c293tll c293tlr (by decide +kernel) c293tll_closed c293tlr_closed
theorem c293trl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293trl.values = true := by
  decide +kernel
theorem c293trr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293trr.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c293trl c293trr (by decide +kernel) c293trl_closed c293trr_closed
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 3931847447
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3332ccccb3031300c80332f00f0003100000c000300f03031
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c30c33c30ff0c33033bc0cefccc800f20033b3003
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 3935047207
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c800f20ccc7303100cc73331000c40cc03330000c000000c000303003031
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03c3303ccc0f300fcc00c0cce3333800ce033c8ccf2303380303
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 3944783207
noncomputable def c296tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f43f1cfc4ff1c0c4c31000300000c7c31
noncomputable def c296tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ffdfff7032f3f43fd03f70fd33f73fd
noncomputable def c296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c296tll c296tlr
noncomputable def c296trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3fb03e03fb0fecfc8ff233cbcf20fcbff2
noncomputable def c296trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf300cc0fcff8ffefffbc0f
noncomputable def c296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c296trl c296trr
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c296t⟩
theorem c296tll_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tll.values = true := by
  decide +kernel
theorem c296tlr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tlr.values = true := by
  decide +kernel
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c296tll c296tlr (by decide +kernel) c296tll_closed c296tlr_closed
theorem c296trl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296trl.values = true := by
  decide +kernel
theorem c296trr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296trr.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c296trl c296trr (by decide +kernel) c296trl_closed c296trr_closed
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 3957455207
noncomputable def c297tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xffe0d00b77e603fe0d0004fe60ffe0d0004fe603fe0d00b77e600000700b77e4000000000001003c1a8000001006e1a80000010001e0d0004fe60
noncomputable def c297tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1e0d00002da100000000022810000016efca1d3fe1400b775703fe140004f570ffe140004f5700001400b77570ffe1400b77570
noncomputable def c297tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33071248504176) c297tlll c297tllr
noncomputable def c297tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xf0009ea9d13fff016efca35ffff016efca35ffff0009fca35000f0009fca3501ff0009fca353fff0009fca3501ff016efca35
noncomputable def c297tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xddd53382ffff016eea9d1000000004538201ff016eea9d13fff0009ea9d1ffff0009ea9d10000016eea9d13fff016eea9d1
noncomputable def c297tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 35115663010257) c297tlrl c297tlrr
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2312328787799457) c297tll c297tlr
noncomputable def c297trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xf00005bbb63fff000b776aaffff000b776aaffff00004f6aafc1b80000068a01ff00004f6aa3fff00004f6aa000f000b776aa
noncomputable def c297trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3ffffddd53fc2000ffddd53fc201fffddd53fc23ffff13d53fc20000713d53fc2000ff13d53fc201fff13d53fc2fffff13d53fc2
noncomputable def c297trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4435120669178806) c297trll c297trlr
noncomputable def c297trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xff009ea84f3fe0d00002c3fffe0d00002c3f8370d000004033c1b8000027eefc1b8000027ee01e0d000004030000700002817
noncomputable def c297trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xffe0d0005bc5ffffff16eea84f01e0d0005bc5f01fff16eea84f3ffff009ea84ffffff009ea84f0000716eea84f3ffff16eea84f
noncomputable def c297trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 35180087519311) c297trrl c297trrr
noncomputable def c297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4503599054143426) c297trl c297trr
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1030792152714) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x5b00b770004f16eea009ea0000200000), (unpackWindows 15 4 5 0xfffff3ffff01fff000fffc1b8ffff03fff001ff0000f08370dffe0d3fe0d01e0d0000700000), c297t⟩
theorem c297tlll_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tlll.values = true := by
  decide +kernel
theorem c297tllr_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tllr.values = true := by
  decide +kernel
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33071248504176) c297tlll c297tllr (by decide +kernel) c297tlll_closed c297tllr_closed
theorem c297tlrl_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tlrl.values = true := by
  decide +kernel
theorem c297tlrr_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tlrr.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 35115663010257) c297tlrl c297tlrr (by decide +kernel) c297tlrl_closed c297tlrr_closed
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2312328787799457) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297trll_closed : every (GhostNGram.checkLocal c297M c297S 3) c297trll.values = true := by
  decide +kernel
theorem c297trlr_closed : every (GhostNGram.checkLocal c297M c297S 3) c297trlr.values = true := by
  decide +kernel
theorem c297trl_closed : every (GhostNGram.checkLocal c297M c297S 3) c297trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4435120669178806) c297trll c297trlr (by decide +kernel) c297trll_closed c297trlr_closed
theorem c297trrl_closed : every (GhostNGram.checkLocal c297M c297S 3) c297trrl.values = true := by
  decide +kernel
theorem c297trrr_closed : every (GhostNGram.checkLocal c297M c297S 3) c297trrr.values = true := by
  decide +kernel
theorem c297trr_closed : every (GhostNGram.checkLocal c297M c297S 3) c297trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 35180087519311) c297trrl c297trrr (by decide +kernel) c297trrl_closed c297trrr_closed
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4503599054143426) c297trl c297trr (by decide +kernel) c297trl_closed c297trr_closed
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 3) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1030792152714) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 3957463207
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30310cf0333c0000c730c000000c0000c30003c0
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c34030d30c3403f103cc400f1c03c703f1
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f80ff233fc803f2300c800f2033c8c3f2
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3f30cf0cf3c3f0f303fb30030c03c30cf
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xcc3300), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 3957471207
noncomputable def c299tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x84162bcf142105804dc5004162bcf1400038af3c3800000000401cb40000100a2d00000400105804dc50
noncomputable def c299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x42179e20b610809b882d002179e20b400809b882d000179e2074ee58002ba15d16000ae8410809b882d
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c299tll c299tlr
noncomputable def c299trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8420013578a0ba00026de0420013578807700579ae00000114e08077000058a82e8000162a0ba00579ae
noncomputable def c299trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8416015e93e1058002a370416015e93d745800040304202bcd78a1080af35e23b96000100c0038002717
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2158966242) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269989275693) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5715e601340010000), (unpackWindows 11 3 5 0x105d21080210002003b9745c20b0416772c0038000), c299t⟩
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tll.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlr.values = true := by
  decide +kernel
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trl.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trr.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2158966242) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269989275693) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 3957495207
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5eb891d3b9a000ae85cd82af556000000008a040006242281000e2bd70e0003aaf5c3800000000401cd4000010000015c48401cd80af5560
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b9b7ae212cee68000403000e0009c5c003e24271701dd5c49a280770057ab600000114e08000484538201dc0001a280775557ab6
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024046312385) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f5c555700aeabd457ad712bd5589080010000), (unpackWindows 4 3 5 0x1dc77340038000), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024046312385) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 3957535207
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d30cf73031000c4303103cc403c00cf0030c000000c000cc30333c0
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f30cf303fb30030c03cc3f2300f800f233cf4c032033c800fe
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xcc3300), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 3957543207
noncomputable def c302tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0333c003f003fc0cc30003c000000c0000c30033c0
noncomputable def c302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf733f10ffc73ff10c3c730f10c0c7303103cc433f1
noncomputable def c302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c302tll c302tlr
noncomputable def c302trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f8cff2300f800fe003c80cf203cf4cf3d300c8c3f2
noncomputable def c302trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0fc3f30cfccf3f300330ff80ffe33ff8300f
noncomputable def c302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c302trl c302trr
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c302t⟩
theorem c302tll_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tll.values = true := by
  decide +kernel
theorem c302tlr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tlr.values = true := by
  decide +kernel
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c302tll c302tlr (by decide +kernel) c302tll_closed c302tlr_closed
theorem c302trl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trl.values = true := by
  decide +kernel
theorem c302trr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trr.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c302trl c302trr (by decide +kernel) c302trl_closed c302trr_closed
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 3957551207
noncomputable def c303tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x310c0c4f3c00cf0333c0fcf00f0c0fc30030c000000c000cc30003c0
noncomputable def c303tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3dcfcf4cf3dfccf40f3df3cf4333dcccf4c33d03cc4033df0cf4f33d
noncomputable def c303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c303tll c303tlr
noncomputable def c303trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f23cfc8c3f2fc3c80cf20cfc830f2cc3cbc032ffcf4c032003c8f0f2
noncomputable def c303trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33c3f0f3c03ff00fcc33fc0fecc00c00fe300fbc03e303f8300f
noncomputable def c303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c303trl c303trr
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c303t⟩
theorem c303tll_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tll.values = true := by
  decide +kernel
theorem c303tlr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tlr.values = true := by
  decide +kernel
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c303tll c303tlr (by decide +kernel) c303tll_closed c303tlr_closed
theorem c303trl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303trl.values = true := by
  decide +kernel
theorem c303trr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303trr.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c303trl c303trr (by decide +kernel) c303trl_closed c303trr_closed
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 3957575207
noncomputable def c304tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c00f3033cc000f0330c000000c0000c3000cc0
noncomputable def c304tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3d00cf4c33d03cf40331000c43031cc0c40f31
noncomputable def c304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209856) c304tll c304tlr
noncomputable def c304trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfe300f8c33e33cf8ccf2003c8c0f2033c8c3f2
noncomputable def c304trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccf0fc3f3f0fcc33c330fcc00c300fcc03f330f
noncomputable def c304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c304trl c304trr
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c304t⟩
theorem c304tll_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tll.values = true := by
  decide +kernel
theorem c304tlr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tlr.values = true := by
  decide +kernel
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209856) c304tll c304tlr (by decide +kernel) c304tll_closed c304tlr_closed
theorem c304trl_closed : every (GhostNGram.checkLocal c304M c304S 2) c304trl.values = true := by
  decide +kernel
theorem c304trr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304trr.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c304trl c304trr (by decide +kernel) c304trl_closed c304trr_closed
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 2) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 3957583207
noncomputable def c305tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fc0000c40fc00cf0333c00ff003cc0cf30030c000000c000cc30003c0
noncomputable def c305tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c8c0f203cf4cf3d300cb3cf100cf40cf1cc0c40f310f3c4c33d
noncomputable def c305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c305tll c305tlr
noncomputable def c305trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fe33ff8ccfe003f8c0fe00ff8c03e30cf8c3f2333c803f233fc8cf3e
noncomputable def c305trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf3f3fcfcc33c3ccfcf33c3f0fcfc3c330f0c03f300fccc3c30cf
noncomputable def c305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c305trl c305trr
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c305t⟩
theorem c305tll_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tll.values = true := by
  decide +kernel
theorem c305tlr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tlr.values = true := by
  decide +kernel
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c305tll c305tlr (by decide +kernel) c305tll_closed c305tlr_closed
theorem c305trl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trl.values = true := by
  decide +kernel
theorem c305trr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trr.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c305trl c305trr (by decide +kernel) c305trl_closed c305trr_closed
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 2) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 3957591207
noncomputable def c306tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b96000b2857658002ca1ec162cd7560000000228100019aea674f05804dd58ec160137562cb4000010000000000401cb40000100000e2cd74e0f058b35d58
noncomputable def c306tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82ec0166ab8003b753ec201dc000162a0bb000058a01dc0166abbbd866ba9ad00000114e0807866ba9ad3f6026ea6b7bd809ba9ad3f619aea6b40005753382
noncomputable def c306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32222456237) c306tll c306tlr
noncomputable def c306trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3f602cd57abbd80b355ea3f6001357abbd8004d5ea01e02cd57a8fded753ec2ef7b5d4fb08003d753ec23f7add4fb0bbdeb753ec201fb5d4fb0a0bb00026e6
noncomputable def c306trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c160166d5fb058059b5701fb9aea13cfdee6ba84fef7b9aea13cfde89ba84fef7a26ea13fb058002b375d96000100c003800271701fa26ea13c003e6ba84f
noncomputable def c306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023678612483) c306trl c306trr
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34015100610) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19ae84dd0059166a01340010000), (unpackWindows 14 3 5 0x3bde9fbd01fb05dbbd81fb001e003b9765f60b3c16772c0038000), c306t⟩
theorem c306tll_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tll.values = true := by
  decide +kernel
theorem c306tlr_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tlr.values = true := by
  decide +kernel
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32222456237) c306tll c306tlr (by decide +kernel) c306tll_closed c306tlr_closed
theorem c306trl_closed : every (GhostNGram.checkLocal c306M c306S 2) c306trl.values = true := by
  decide +kernel
theorem c306trr_closed : every (GhostNGram.checkLocal c306M c306S 2) c306trr.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023678612483) c306trl c306trr (by decide +kernel) c306trl_closed c306trr_closed
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 2) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34015100610) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 3960647207
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff1cffc433f1ccfc40ff10c0c7303100000c000000c403f1
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3ccffecc00c300f303f8c3fe003c80ff2003f80ffe
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 2) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 3963847207
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2cfc8ff2f3cb0f233c83f2c0c8c31f0c40310003000c0c40f2
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc03303cccf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 4226247227
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2300f031c0cb00c000000c00c40f2
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 4229447287
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c31f0c7032c03003100030000033031
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003300cc0fc338cce33cbcf2033bcce
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 4235847287
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2f0c4032c0c8031c0c400c0003000c030c31
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fcce000cc03033b0cef3c800ec038cce
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 4239047287
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2f0c4032c0c8031c0c400c0003000c030c31
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc03003f00f333bccef3c80cec338003
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 4245447287
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c31300c8303130c300031030c4c30030030cc0000000c00000c00cc0c
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0f03f00c3c0c0f3303cc30f3003c300c00ce30cc800f2c000f3c03
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 4248647287
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c8c0f20ccc73331300c83031cc0c4c00c00000c000000c40331
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f30030c03f300f03338ccce333c800ce3033b0003
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 2) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 4251847287
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc320f0c4c0320c0c4c30c000c40c3133030c30030030cc0000000c00000c00030c
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0fcc30c300fc030f33030030c30c3cf00f3003c300c00ce30cc800f2c000f0303
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 4255047287
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032330c8303130c3000310f0c4c300300300c0000000c00033000cc0c
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0f03f00c3c0c0f3303cc30f0c03cf00f0003003c800cecc00c0303
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 4271047287
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c31f0c7032c03003100030000033031
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003300cc0fc3f8cfe33cbcf203fbcfe
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 4280647287
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032003c833f103fc43ff1000c4303100000c0003003003f1
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3f30030c03c33cf03ff8cffe003f8c0fe30ffb0003
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
