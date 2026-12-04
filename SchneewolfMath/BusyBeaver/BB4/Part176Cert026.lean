import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c2167M : Machine 4 := unpackMachine4 14121277597
noncomputable def c2167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0c8c3e0ffc0f133f7cfc00c0cfcf0c7cfd
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2167t⟩
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  decide +kernel
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 15401277217
noncomputable def c2168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcc3e0ffcfff33f7cfd00c3c3103c7c32
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2168t⟩
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  decide +kernel
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 16681277217
noncomputable def c2169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff33fbcfef3fcc3ef3f7c32f0f4030f0c40f133f7c3e
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2169t⟩
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  decide +kernel
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 18025277217
noncomputable def c2170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3c4cfdf3f40f100c3030f0c4cf1
noncomputable def c2170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fbc03f0ffcff
noncomputable def c2170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2170tl c2170tr
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2170t⟩
theorem c2170tl_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tl.values = true := by
  decide +kernel
theorem c2170tr_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tr.values = true := by
  decide +kernel
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2170tl c2170tr (by decide +kernel) c2170tl_closed c2170tr_closed
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 18665277217
noncomputable def c2171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2171t⟩
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  decide +kernel
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 20521277237
noncomputable def c2172t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0cffc00f13c3f7f03200f300fcc000c0000c00330f031
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2172t⟩
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172t.values = true := by
  decide +kernel
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 20521277277
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fd0fff430fd3c3f433fd3c0c400f1000c00ff003f300ff1
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc03ff0cffc0fff0cff80ffefc0c8303e00ff83ffe
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 20521277297
noncomputable def c2174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff40ff13c3f4f031000c00ff003f3000f1
noncomputable def c2174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc33ff03ffc3ffefc0c8303e0cff803ff
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2174t⟩
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tl.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tr.values = true := by
  decide +kernel
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 20521277337
noncomputable def c2175tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3030c3c33f0c0030c0c00c03300fc3c0c
noncomputable def c2175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d0fc7ff1f0f40f1ff33c31fcc7cf1
noncomputable def c2175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2175tll c2175tlr
noncomputable def c2175trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3ef0cbf32f3f4ffdfff7cf2
noncomputable def c2175trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffffe33fbcfe3ff8cff
noncomputable def c2175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2175trl c2175trr
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2175t⟩
theorem c2175tll_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tll.values = true := by
  decide +kernel
theorem c2175tlr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tlr.values = true := by
  decide +kernel
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2175tll c2175tlr (by decide +kernel) c2175tll_closed c2175tlr_closed
theorem c2175trl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175trl.values = true := by
  decide +kernel
theorem c2175trr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175trr.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2175trl c2175trr (by decide +kernel) c2175trl_closed c2175trr_closed
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 20521277377
noncomputable def c2176tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c7f3103c4fcc00c03f00f33fcc
noncomputable def c2176tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff7c3d0fc4ff1ffc7f3d
noncomputable def c2176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2176tll c2176tlr
noncomputable def c2176trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cfbff20ccbf32f3c8c3e
noncomputable def c2176trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f8ffefffbcff
noncomputable def c2176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2176trl c2176trr
noncomputable def c2176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2176tl c2176tr
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2176t⟩
theorem c2176tll_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tll.values = true := by
  decide +kernel
theorem c2176tlr_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tlr.values = true := by
  decide +kernel
theorem c2176tl_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2176tll c2176tlr (by decide +kernel) c2176tll_closed c2176tlr_closed
theorem c2176trl_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176trl.values = true := by
  decide +kernel
theorem c2176trr_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176trr.values = true := by
  decide +kernel
theorem c2176tr_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2176trl c2176trr (by decide +kernel) c2176trl_closed c2176trr_closed
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2176tl c2176tr (by decide +kernel) c2176tl_closed c2176tr_closed
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 20521277437
noncomputable def c2177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13ff3ffcf0c4cfcf3f03f000c3c30f0f03fc
noncomputable def c2177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3e33fbffd33f7cfdf0c8ffe
noncomputable def c2177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2177tl c2177tr
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2177t⟩
theorem c2177tl_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tl.values = true := by
  decide +kernel
theorem c2177tr_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tr.values = true := by
  decide +kernel
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2177tl c2177tr (by decide +kernel) c2177tl_closed c2177tr_closed
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 20521277457
noncomputable def c2178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f10fc7c3d3ff3ffc00c03f00ff3c31
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff33f8ffefff7c3230f8cff
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2178t⟩
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tl.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 20521277477
noncomputable def c2179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f10fc7c3d3ff3ffc00c03f00ff3c31
noncomputable def c2179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff3f8ffef0c8c3e33fbffe
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2179t⟩
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tl.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tr.values = true := by
  decide +kernel
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 20521277497
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc7c3d3ff3ffc00c03f00ff3c31
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff33f8ffefff7c3230f8cff
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 20521277537
noncomputable def c2181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc7c3d3ff3ffc00c03f00ff3c31
noncomputable def c2181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff33f8ffefff7c3230f8cff
noncomputable def c2181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2181tl c2181tr
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2181t⟩
theorem c2181tl_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tl.values = true := by
  decide +kernel
theorem c2181tr_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tr.values = true := by
  decide +kernel
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2181tl c2181tr (by decide +kernel) c2181tl_closed c2181tr_closed
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 20521277557
noncomputable def c2182t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff0cffbf0320c0f83ffe3cff40ff13c3f4f031000c00ffc003c4fffd
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2182t⟩
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182t.values = true := by
  decide +kernel
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 20521277577
noncomputable def c2183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4ffd0fc7c3d33f7ffcf0c43fc00c03f03ff00f1
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3fe3ff8c3ef0c83f233fbffe
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2183t⟩
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tl.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 22185277217
noncomputable def c2184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c8ffdfff7cfdfcf4cfd0ff7ff1f3c43f1fcc40300cc3c3103c7c3d
noncomputable def c2184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffff83c3f3ffcfefcf8cfef0fbcf2ffc8c3e3cf8ffe
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2184t⟩
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tl.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tr.values = true := by
  decide +kernel
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 22825277217
noncomputable def c2185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03c43f100c03f0f0c7c3d
noncomputable def c2185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ff83f3f0c8c3e33f8cff
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2185t⟩
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tl.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tr.values = true := by
  decide +kernel
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 23081277217
noncomputable def c2186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbcfd3ff7ffd0fc7c3d00c3c3103c4cfd
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ffbffe30f8cfe0ff8cff
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2186t⟩
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tl.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 24745277217
noncomputable def c2187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff7c32f3f7f3d33f4ffdffc40f1f3c7c3100c0330fcc7c3d
noncomputable def c2187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc3c333fc3fff3f8f3efcf8c3ef3cbff2f0fbffe
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2187t⟩
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tl.values = true := by
  decide +kernel
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tr.values = true := by
  decide +kernel
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 25385277217
noncomputable def c2188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf0f4cfdf3f40f100c03f0f0c43f1
noncomputable def c2188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f330f8cfe3ff8cff
noncomputable def c2188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2188tl c2188tr
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2188t⟩
theorem c2188tl_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tl.values = true := by
  decide +kernel
theorem c2188tr_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tr.values = true := by
  decide +kernel
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2188tl c2188tr (by decide +kernel) c2188tl_closed c2188tr_closed
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 553317217
noncomputable def c2189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fb00330f80fe33fbc0d30c80f100c3c313037c32
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2189t⟩
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189t.values = true := by
  decide +kernel
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 4585317217
noncomputable def c2190tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4c0df037c3100c0c3030c40f1
noncomputable def c2190tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cbc3203cbfcd3337ccd3f34032
noncomputable def c2190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2190tll c2190tlr
noncomputable def c2190trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f80fe33f803ecfc8ff2ffc8c3e
noncomputable def c2190trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33f033cff8ffefff800f
noncomputable def c2190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2190trl c2190trr
noncomputable def c2190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2190tl c2190tr
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2190t⟩
theorem c2190tll_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190tll.values = true := by
  decide +kernel
theorem c2190tlr_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190tlr.values = true := by
  decide +kernel
theorem c2190tl_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2190tll c2190tlr (by decide +kernel) c2190tll_closed c2190tlr_closed
theorem c2190trl_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190trl.values = true := by
  decide +kernel
theorem c2190trr_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190trr.values = true := by
  decide +kernel
theorem c2190tr_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2190trl c2190trr (by decide +kernel) c2190trl_closed c2190trr_closed
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2190tl c2190tr (by decide +kernel) c2190tl_closed c2190tr_closed
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 10985317217
noncomputable def c2191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cbf0323c337f0cdf00c8f00dfc034f031000c33030003c7c0cd
noncomputable def c2191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3000ff003cf3fefcffbc0333c3fbf0fefc3c8303e0c3f833fe
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c2191t⟩
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191tl.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191tr.values = true := by
  decide +kernel
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 21225317217
noncomputable def c2192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1c3c3c3100c0c3003c00f1
noncomputable def c2192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33fbcfec0cfc32f0340cdc334c3e
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2192t⟩
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tl.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tr.values = true := by
  decide +kernel
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 23785317217
noncomputable def c2193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c80f2c3cbfcdf334fcdf0cb0cdf0340cd03c403030c3c31c3c4ccd
noncomputable def c2193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3ff0333ffbffe00fc3fe33fbcfeffc83f2cfc8ff230fb3fe
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2193t⟩
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tl.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tr.values = true := by
  decide +kernel
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 2473317217
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23337ccdf0cb0f100c3c3103c7c0d
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3ffbffec0cc3fe30f8cfef3fb3fe
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 15273317217
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccdf0c80cdc334ccd03c70f100c0c30f0c7c0d
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcffefffb033f3f83fef3c8c3e33fb3fe
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 745333297
noncomputable def c2196tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c33f00c00c33300cfccc0300c3c0333330f0cc03330c0cc00030cc0c0033030cc0f330
noncomputable def c2196tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c4ccf1f33c40cf13c3c7f0f1c33c400f13c0c7f0313cc33c30c0cc33330cfcc3300f1
noncomputable def c2196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c2196tll c2196tlr
noncomputable def c2196trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0fbf0320c0f8fccd0f3373ccdff334cccd033370ccd30334fcf1ff3c7f00df0337cccd
noncomputable def c2196trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf3c33ccccf3f03cf00f3303cc0cf3f00cff0fe300cff33ecccf8f33e3c3f800f3
noncomputable def c2196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c2196trl c2196trr
noncomputable def c2196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c2196tl c2196tr
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2196t⟩
theorem c2196tll_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tll.values = true := by
  decide +kernel
theorem c2196tlr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tlr.values = true := by
  decide +kernel
theorem c2196tl_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c2196tll c2196tlr (by decide +kernel) c2196tll_closed c2196tlr_closed
theorem c2196trl_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196trl.values = true := by
  decide +kernel
theorem c2196trr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196trr.values = true := by
  decide +kernel
theorem c2196tr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c2196trl c2196trr (by decide +kernel) c2196trl_closed c2196trr_closed
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c2196tl c2196tr (by decide +kernel) c2196tl_closed c2196tr_closed
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 1321333397
noncomputable def c2197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7c0c00c30303033c31
noncomputable def c2197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303ccfef0c8c3ef0fbcfe
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2197t⟩
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197tl.values = true := by
  decide +kernel
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197tr.values = true := by
  decide +kernel
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 9001333397
noncomputable def c2198t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ff0320c0f8f0fe003c4000d000c0f00c3c0c7f00d
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2198t⟩
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198t.values = true := by
  decide +kernel
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 10281333397
noncomputable def c2199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c7c0d00c8c3100c0c0cf033c31
noncomputable def c2199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3f800f303fc3e0fc803e30f8cfe
noncomputable def c2199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2199tl c2199tr
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2199t⟩
theorem c2199tl_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199tl.values = true := by
  decide +kernel
theorem c2199tr_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199tr.values = true := by
  decide +kernel
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2199tl c2199tr (by decide +kernel) c2199tl_closed c2199tr_closed
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 15401333397
noncomputable def c2200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3f8c3e33f803ff037c3103c7c0c00c0c0c30c7c32
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2200t⟩
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  decide +kernel
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 21801333397
noncomputable def c2201tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281017b8ddb0f133ee376c3c01520000a040548016c3c00000000600000636c180000b8db309133e8016c3c
noncomputable def c2201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5ee36c5e19f5e0002d54bd7db1bb559f5f6c6ed54054db1b9b10000cc44a040005b1b6152a5e0002c74054db1b64d
noncomputable def c2201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 114832001) c2201tll c2201tlr
noncomputable def c2201trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbd5db1bab24cfa0055eb805ee3757ae4cfb8dd5eb8002e36c48e4cfb8dd9784a928000382000a00012380548007796
noncomputable def c2201trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa99eed8df7000a0b6369ca9982d8df7000bbb637dca99eed8eee9f560002b6a7d5db1bada2a660b63bb80006d98897
noncomputable def c2201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 786009798) c2201trl c2201trr
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1322447365601) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb637bb6016c6d98c6ec005b1b60000), (unpackWindows 6 3 5 0x133e80bd2a6602a40028000), c2201t⟩
theorem c2201tll_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tll.values = true := by
  decide +kernel
theorem c2201tlr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tlr.values = true := by
  decide +kernel
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 114832001) c2201tll c2201tlr (by decide +kernel) c2201tll_closed c2201tlr_closed
theorem c2201trl_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201trl.values = true := by
  decide +kernel
theorem c2201trr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201trr.values = true := by
  decide +kernel
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 786009798) c2201trl c2201trr (by decide +kernel) c2201trl_closed c2201trr_closed
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1322447365601) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 745333497
noncomputable def c2202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3cf0c7c3c00c3c3030f033c
noncomputable def c2202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f3fbc3333ccc3e3337ccdf0c8cfe
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2202t⟩
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tl.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tr.values = true := by
  decide +kernel
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 2601333597
noncomputable def c2203tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbdb2bba0a99f6caee80001d62bb0000282caee82a660b2bba13348016cbc0152aedb2f0002abacca4000000006000002bac1800152005b2f1334abb6cbc
noncomputable def c2203tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x54d95d64d9a5e0002d5533480169a94cd2aeda6a4054d95d9b100016575854a978000b1d0000000ca0400075832810000c574a04054abac9a9
noncomputable def c2203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796673) c2203tll c2203tlr
noncomputable def c2203trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a676576ac933480157ce000a0001238002abac48e0152001de5805d2bb65654cf4aed959405d00165659a5f6576d540082bac5654cf40059594a928000382
noncomputable def c2203trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f6d9d272a67db6749c0007599817000a0b6749ca9982d9d27000bd6293d8a9982ca4f64cd2aed5f3a6998000ada9a676576b68a99f6ca4f6
noncomputable def c2203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22728628174) c2203trl c2203trr
noncomputable def c2203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727956446037) c2203tl c2203tr
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb2baaed800b2baced940b2bac50000), (unpackWindows 5 3 5 0x15334cd202a40028000), c2203t⟩
theorem c2203tll_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tll.values = true := by
  decide +kernel
theorem c2203tlr_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tlr.values = true := by
  decide +kernel
theorem c2203tl_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796673) c2203tll c2203tlr (by decide +kernel) c2203tll_closed c2203tlr_closed
theorem c2203trl_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203trl.values = true := by
  decide +kernel
theorem c2203trr_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203trr.values = true := by
  decide +kernel
theorem c2203tr_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22728628174) c2203trl c2203trr (by decide +kernel) c2203trl_closed c2203trr_closed
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727956446037) c2203tl c2203tr (by decide +kernel) c2203tl_closed c2203tr_closed
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 3881333597
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c70f1f034c3100c0c3cf0f3c31
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333fcfec0f8c3e33f80cf
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 9001333597
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30dfcc37f00d3ccc400f1ff034f33c3c0c4f03c000c00c303f0f0fc31
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0f33cfcfe0f0f8f0fe3cffbf0f2ff3cbfc32ff337f032fccc8303e
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 10281333597
noncomputable def c2206tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4f3c00c0c3cf0f3f3c
noncomputable def c2206tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbccdff37c0df3c4ff1ffc7f0d
noncomputable def c2206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2206tll c2206tlr
noncomputable def c2206trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f83f2fcc80f2f3cbff2
noncomputable def c2206trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cffefcf8cfef3fbffe
noncomputable def c2206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2206trl c2206trr
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2206t⟩
theorem c2206tll_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tll.values = true := by
  decide +kernel
theorem c2206tlr_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tlr.values = true := by
  decide +kernel
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2206tll c2206tlr (by decide +kernel) c2206tll_closed c2206tlr_closed
theorem c2206trl_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206trl.values = true := by
  decide +kernel
theorem c2206trr_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206trr.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2206trl c2206trr (by decide +kernel) c2206trl_closed c2206trr_closed
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 14121333597
noncomputable def c2207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfe30f8cfe03fc0f1f037c3c00c0c3cf0c7c32
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2207t⟩
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  decide +kernel
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 16681333597
noncomputable def c2208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3fbc3e33f80fff0c80f1f037c3c00c0c3cf0c4c3e
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2208t⟩
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  decide +kernel
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 5545357217
noncomputable def c2209tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fcc3c31fcc433000c0c30f0c0f30
noncomputable def c2209tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc32fcc8ccdf037f0d0337ccd
noncomputable def c2209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2209tll c2209tlr
noncomputable def c2209trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cffefff8cfef0f8f3efcfbcfe
noncomputable def c2209trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0fcc0c0c3c30fc0f
noncomputable def c2209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c2209trl c2209trr
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2209t⟩
theorem c2209tll_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tll.values = true := by
  decide +kernel
theorem c2209tlr_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tlr.values = true := by
  decide +kernel
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2209tll c2209tlr (by decide +kernel) c2209tll_closed c2209tlr_closed
theorem c2209trl_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209trl.values = true := by
  decide +kernel
theorem c2209trr_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209trr.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c2209trl c2209trr (by decide +kernel) c2209trl_closed c2209trr_closed
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 6185357217
noncomputable def c2210tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ff0f0c7f31f3c03f000c00f033c0ff0
noncomputable def c2210tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8fcdff37c32fc37ccd0fc7ff1f0343cd
noncomputable def c2210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2210tll c2210tlr
noncomputable def c2210trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcfe3ffbffe3cfbf3effc8c3ef0f8cfe
noncomputable def c2210trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0fcf3f3cccc0f3c3ccc0f
noncomputable def c2210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2210trl c2210trr
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2210t⟩
theorem c2210tll_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tll.values = true := by
  decide +kernel
theorem c2210tlr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tlr.values = true := by
  decide +kernel
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2210tll c2210tlr (by decide +kernel) c2210tll_closed c2210tlr_closed
theorem c2210trl_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210trl.values = true := by
  decide +kernel
theorem c2210trr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210trr.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2210trl c2210trr (by decide +kernel) c2210trl_closed c2210trr_closed
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 7721357237
noncomputable def c2211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c4c0c00c30300033c0c
noncomputable def c2211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfe303fc3ef037c3230f8cfe
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2211t⟩
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tl.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tr.values = true := by
  decide +kernel
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 7721357277
noncomputable def c2212tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0340f1f3c7ff1f033c3100c000c3033f31
noncomputable def c2212tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332c0cbc320ccbfcd3337ccd3f34032
noncomputable def c2212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2212tll c2212tlr
noncomputable def c2212trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cf83f203c8cf2f3cbff2
noncomputable def c2212trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3fffef3f83fe3ff8c0f
noncomputable def c2212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2212trl c2212trr
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2212t⟩
theorem c2212tll_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tll.values = true := by
  decide +kernel
theorem c2212tlr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tlr.values = true := by
  decide +kernel
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2212tll c2212tlr (by decide +kernel) c2212tll_closed c2212tlr_closed
theorem c2212trl_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212trl.values = true := by
  decide +kernel
theorem c2212trr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212trr.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2212trl c2212trr (by decide +kernel) c2212trl_closed c2212trr_closed
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 7721357337
noncomputable def c2213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03ccfef0c8c3ef3fbc3103c4c0c00c000cf033c0d
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2213t⟩
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  decide +kernel
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 7721357377
noncomputable def c2214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f0c40f1f037c0c00c000c3030c31
noncomputable def c2214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfe303cc3e03c83f200fbc3e
noncomputable def c2214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2214tl c2214tr
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2214t⟩
theorem c2214tl_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tl.values = true := by
  decide +kernel
theorem c2214tr_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tr.values = true := by
  decide +kernel
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2214tl c2214tr (by decide +kernel) c2214tl_closed c2214tr_closed
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 7721357397
noncomputable def c2215t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c303e3c3f8000f003c7f00d000c0300c3c0c7f032
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2215t⟩
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 2) c2215t.values = true := by
  decide +kernel
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 7721357437
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc337f30d0c337f00d3ccc400f1ff034f0310c0f03c3c3f0c000303c0c00c303ccc0fc31
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf30f3f03c030f3cff8f0fe3f3f8f00f0c0fbf0f2ff3cbfc32ff337f032fccc83c3e
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 7721357457
noncomputable def c2217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f33fbc3230fbcfe03c4c31f0c4c3c00c003cf0f3c0d
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2217t⟩
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  decide +kernel
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 7721357477
noncomputable def c2218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0340f13037c3c00c003c30f3c31
noncomputable def c2218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303ccfef0c8c3e03fbcfe
noncomputable def c2218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2218tl c2218tr
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2218t⟩
theorem c2218tl_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218tl.values = true := by
  decide +kernel
theorem c2218tr_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218tr.values = true := by
  decide +kernel
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2218tl c2218tr (by decide +kernel) c2218tl_closed c2218tr_closed
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 7721357537
noncomputable def c2219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f00fc33f003c00c00f00fc0c3c
noncomputable def c2219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df3c43f1ffc7f313ff3ffcf0c40f1
noncomputable def c2219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2219tll c2219tlr
noncomputable def c2219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0fbf32f337fcdf0cbcf2
noncomputable def c2219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fc0f3c3fffe33fbcfe3ff8c0f
noncomputable def c2219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2219trl c2219trr
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2219t⟩
theorem c2219tll_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tll.values = true := by
  decide +kernel
theorem c2219tlr_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tlr.values = true := by
  decide +kernel
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2219tll c2219tlr (by decide +kernel) c2219tll_closed c2219tlr_closed
theorem c2219trl_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219trl.values = true := by
  decide +kernel
theorem c2219trr_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219trr.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2219trl c2219trr (by decide +kernel) c2219trl_closed c2219trr_closed
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 7721357577
noncomputable def c2220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c4c0df037c3c00c003c30f3c31
noncomputable def c2220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303ccfe0fc8c3e03fbcfe
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2220t⟩
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tl.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tr.values = true := by
  decide +kernel
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 7721357597
noncomputable def c2221tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a72095aab32bc8256aaccaf2eabaab0a9cdaaeaaccaf36abaab0002daaeaa4000a095aa900005aae180000000006000003aae180000aeabaa90a9cbaaeaac
noncomputable def c2221tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e56004b3657958012cd94e572b572e5795cad5cb9cada0002515395d5d5cb95e5757572e4a96800091d0000000ca0400055c3281015357572e4054cad5cb9
noncomputable def c2221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796673) c2221tll c2221tlr
noncomputable def c2221trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcaf2095975939580116e62a736ab975b2bcdaae5d62a72095975b2bc80008ca2a72eab9758002daae48e000a0001238002baae48e0152001da5b2bcbaae5d6
noncomputable def c2221trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1395cad57675e572b55d9d395d5d57675e575755d9c054cad57674e56004acdd7958012b3700015755c5c0004ad57170152004acdc054d5d5767
noncomputable def c2221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620679136998) c2221trl c2221trr
noncomputable def c2221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726520562562) c2221tl c2221tr
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x95a56ad5d500256ab9d570000), (unpackWindows 7 3 5 0x195e4a9caf2b4e5602a40028000), c2221t⟩
theorem c2221tll_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221tll.values = true := by
  decide +kernel
theorem c2221tlr_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221tlr.values = true := by
  decide +kernel
theorem c2221tl_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796673) c2221tll c2221tlr (by decide +kernel) c2221tll_closed c2221tlr_closed
theorem c2221trl_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221trl.values = true := by
  decide +kernel
theorem c2221trr_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221trr.values = true := by
  decide +kernel
theorem c2221tr_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620679136998) c2221trl c2221trr (by decide +kernel) c2221trl_closed c2221trr_closed
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726520562562) c2221tl c2221tr (by decide +kernel) c2221tl_closed c2221tr_closed
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 9001357217
noncomputable def c2222t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c03c00fefc0c8303e3c3f8300dfc034f031000c00031003c43032
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2222t⟩
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222t.values = true := by
  decide +kernel
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 11945357217
noncomputable def c2223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff3f8003003fc3230f80f100c3c31f034cfe
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2223t⟩
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  decide +kernel
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 12585357217
noncomputable def c2224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cccfef3f800ff0c83f1f037c3100c00f003c4c3e
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2224t⟩
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  decide +kernel
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 14505357217
noncomputable def c2225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f313fc3ff0f0c4cf000c3c30fcc3cf0
noncomputable def c2225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f37ccd0f37f0df3c7ff1f034ccd
noncomputable def c2225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2225tll c2225tlr
noncomputable def c2225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0f8f3efcfbff2f0cbf32f3c8c3e
noncomputable def c2225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f3ffbffe0c0fc3f
noncomputable def c2225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2225trl c2225trr
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2225t⟩
theorem c2225tll_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tll.values = true := by
  decide +kernel
theorem c2225tlr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tlr.values = true := by
  decide +kernel
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2225tll c2225tlr (by decide +kernel) c2225tll_closed c2225tlr_closed
theorem c2225trl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225trl.values = true := by
  decide +kernel
theorem c2225trr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225trr.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2225trl c2225trr (by decide +kernel) c2225trl_closed c2225trr_closed
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 15145357217
noncomputable def c2226tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31f3c0ff0ffc00f000c3c30fcc0cf0
noncomputable def c2226tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdfc34ccdf337ff103c7cf10fc7c0d
noncomputable def c2226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2226tll c2226tlr
noncomputable def c2226trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cfbcf2ff37c32fccbff2
noncomputable def c2226trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc333f3f8ffefff8c3f
noncomputable def c2226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2226trl c2226trr
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2226t⟩
theorem c2226tll_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tll.values = true := by
  decide +kernel
theorem c2226tlr_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tlr.values = true := by
  decide +kernel
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2226tll c2226tlr (by decide +kernel) c2226tll_closed c2226tlr_closed
theorem c2226trl_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226trl.values = true := by
  decide +kernel
theorem c2226trr_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226trr.values = true := by
  decide +kernel
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2226trl c2226trr (by decide +kernel) c2226trl_closed c2226trr_closed
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 15337357217
noncomputable def c2227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f313fc3ff0f0c4cf000c3c30fcc3cf0
noncomputable def c2227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcdf3343cd3f37f0df3c7ff1f034ccd
noncomputable def c2227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2227tll c2227tlr
noncomputable def c2227trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe3cfbf3e33f8c3efccbcf2ffcbc3e
noncomputable def c2227trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc3f3fff833303ccc3f
noncomputable def c2227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2227trl c2227trr
noncomputable def c2227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2227tl c2227tr
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2227t⟩
theorem c2227tll_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tll.values = true := by
  decide +kernel
theorem c2227tlr_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tlr.values = true := by
  decide +kernel
theorem c2227tl_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2227tll c2227tlr (by decide +kernel) c2227tll_closed c2227tlr_closed
theorem c2227trl_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227trl.values = true := by
  decide +kernel
theorem c2227trr_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227trr.values = true := by
  decide +kernel
theorem c2227tr_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2227trl c2227trr (by decide +kernel) c2227trl_closed c2227trr_closed
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2227tl c2227tr (by decide +kernel) c2227tl_closed c2227tr_closed
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 20521357237
noncomputable def c2228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4cccf3300cc00c000cc0330cc
noncomputable def c2228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30fcc3ec3c7c0df0c8cfe
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2228t⟩
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tl.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tr.values = true := by
  decide +kernel
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 20521357277
noncomputable def c2229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4ccc00c00ccc333ccc
noncomputable def c2229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30fcc3ef0c803ec0f8cfe
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2229t⟩
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tl.values = true := by
  decide +kernel
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tr.values = true := by
  decide +kernel
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 20521357337
noncomputable def c2230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0340f1f3c7c313333cccfcc7f0c0c30f0c30300300cc000cf0300cc
noncomputable def c2230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cffffef3f8ffe30fff3ef0f8f3ef3cbccdf0cbf3230f8cfe
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2230t⟩
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tl.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tr.values = true := by
  decide +kernel
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 20521357377
noncomputable def c2231tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3103c7ccc00c00cc3333c31
noncomputable def c2231tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccbfcdf0cbf0d3fc7ff1f037ccd
noncomputable def c2231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2231tll c2231tlr
noncomputable def c2231trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cfbff203cbcf20fc8c3e
noncomputable def c2231trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffffe33fbcfe3ff8c3f
noncomputable def c2231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2231trl c2231trr
noncomputable def c2231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2231tl c2231tr
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2231t⟩
theorem c2231tll_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tll.values = true := by
  decide +kernel
theorem c2231tlr_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tlr.values = true := by
  decide +kernel
theorem c2231tl_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2231tll c2231tlr (by decide +kernel) c2231tll_closed c2231tlr_closed
theorem c2231trl_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231trl.values = true := by
  decide +kernel
theorem c2231trr_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231trr.values = true := by
  decide +kernel
theorem c2231tr_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2231trl c2231trr (by decide +kernel) c2231trl_closed c2231trr_closed
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2231tl c2231tr (by decide +kernel) c2231tl_closed c2231tr_closed
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 20521357437
noncomputable def c2232tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c2232tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc343f1ffc7c0dfcc40f133f3cfcf0c7cf1
noncomputable def c2232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2232tll c2232tlr
noncomputable def c2232trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3ef0cbf32f334fcdff37cf2
noncomputable def c2232trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe33fbcfe3ff8c3f
noncomputable def c2232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2232trl c2232trr
noncomputable def c2232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2232tl c2232tr
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2232t⟩
theorem c2232tll_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tll.values = true := by
  decide +kernel
theorem c2232tlr_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tlr.values = true := by
  decide +kernel
theorem c2232tl_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2232tll c2232tlr (by decide +kernel) c2232tll_closed c2232tlr_closed
theorem c2232trl_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232trl.values = true := by
  decide +kernel
theorem c2232trr_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232trr.values = true := by
  decide +kernel
theorem c2232tr_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2232trl c2232trr (by decide +kernel) c2232trl_closed c2232trr_closed
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2232tl c2232tr (by decide +kernel) c2232tl_closed c2232tr_closed
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 20521357457
noncomputable def c2233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7c3103c4cfc00c00f003f3cfc
noncomputable def c2233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccfef037c3230fbcfe
noncomputable def c2233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2233tl c2233tr
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2233t⟩
theorem c2233tl_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tl.values = true := by
  decide +kernel
theorem c2233tr_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tr.values = true := by
  decide +kernel
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2233tl c2233tr (by decide +kernel) c2233tl_closed c2233tr_closed
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 20521357477
noncomputable def c2234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33f8c3ef0fbcfef037c3103c4cfc00c00fcf3f3c32
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2234t⟩
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  decide +kernel
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 20521357497
noncomputable def c2235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccfef0c8c3ef3fbc3103c4cfc00c00fcf3f3c0d
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2235t⟩
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  decide +kernel
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 20521357537
noncomputable def c2236tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c03f003f3cfc
noncomputable def c2236tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0dfc343f1fcc40f1f3c7ff1
noncomputable def c2236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2236tll c2236tlr
noncomputable def c2236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cffffef3f8ffe30fff3ef0f8f3effcbc32fccbcf230f8cfe
noncomputable def c2236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2236tl c2236tr
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2236t⟩
theorem c2236tll_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tll.values = true := by
  decide +kernel
theorem c2236tlr_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tlr.values = true := by
  decide +kernel
theorem c2236tl_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2236tll c2236tlr (by decide +kernel) c2236tll_closed c2236tlr_closed
theorem c2236tr_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tr.values = true := by
  decide +kernel
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2236tl c2236tr (by decide +kernel) c2236tl_closed c2236tr_closed
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 20521357577
noncomputable def c2237tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4cfc00c00f003f3cfc
noncomputable def c2237tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8fcdff34ccdffc7c0dfc37ccd
noncomputable def c2237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2237tll c2237tlr
noncomputable def c2237trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f3efcf8c3ef3c83f2ffcbc3e
noncomputable def c2237trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0ff8ffefffbc3f
noncomputable def c2237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2237trl c2237trr
noncomputable def c2237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2237tl c2237tr
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2237t⟩
theorem c2237tll_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tll.values = true := by
  decide +kernel
theorem c2237tlr_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tlr.values = true := by
  decide +kernel
theorem c2237tl_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2237tll c2237tlr (by decide +kernel) c2237tll_closed c2237tlr_closed
theorem c2237trl_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237trl.values = true := by
  decide +kernel
theorem c2237trr_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237trr.values = true := by
  decide +kernel
theorem c2237tr_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2237trl c2237trr (by decide +kernel) c2237trl_closed c2237trr_closed
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2237tl c2237tr (by decide +kernel) c2237tl_closed c2237tr_closed
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 21801357217
noncomputable def c2238tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5bb64d7c9bbeed935f25f75800081d000a0856496efb80007c10000d934a04000564d2810000000060005480002810000000ca04a95800081d
noncomputable def c2238tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2dde0856574002d64d95d2ddf5936575f77d64d95d000ad936574b77b64d95dbbef5935f2405b82157c9bbee0855f25f77b64d95d
noncomputable def c2238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24652339145) c2238tll c2238tlr
noncomputable def c2238trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7ddf0acaed9f77c9b2bb6000b0acaed8b77c2b2bb60152001d658002c9b2bb62a4a0000e09f778000382000a0001238b77c9b2bb6
noncomputable def c2238trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbbef0ac9afc05bc9b26bfbbef26c9afc05bc2b26bf00010ac9a5c0548010aaf2dde0042f59f778010bd6000126c9a5eefb8010aaf
noncomputable def c2238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228607477182) c2238trl c2238trr
noncomputable def c2238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2162384001373) c2238tl c2238tr
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x85615949b200215935b268000), (unpackWindows 7 3 5 0x177dc05bbeef2dde02a40028000), c2238t⟩
theorem c2238tll_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238tll.values = true := by
  decide +kernel
theorem c2238tlr_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238tlr.values = true := by
  decide +kernel
theorem c2238tl_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24652339145) c2238tll c2238tlr (by decide +kernel) c2238tll_closed c2238tlr_closed
theorem c2238trl_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238trl.values = true := by
  decide +kernel
theorem c2238trr_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238trr.values = true := by
  decide +kernel
theorem c2238tr_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228607477182) c2238trl c2238trr (by decide +kernel) c2238trl_closed c2238trr_closed
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2162384001373) c2238tl c2238tr (by decide +kernel) c2238tl_closed c2238tr_closed
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 24745357217
noncomputable def c2239tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037cf1ffc7f3100c0330f0c40f1
noncomputable def c2239tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbf32f337fcdf0cbcf2
noncomputable def c2239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2239tll c2239tlr
noncomputable def c2239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3f0f0cc3f3ffbf3e33fbcfefff8f3f
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2239t⟩
theorem c2239tll_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tll.values = true := by
  decide +kernel
theorem c2239tlr_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tlr.values = true := by
  decide +kernel
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2239tll c2239tlr (by decide +kernel) c2239tll_closed c2239tlr_closed
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tr.values = true := by
  decide +kernel
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 25385357217
noncomputable def c2240tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf10fc7f3100c03f0f0c40f1
noncomputable def c2240tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcf2ffcbc32fc37ccdff37f32
noncomputable def c2240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2240tll c2240tlr
noncomputable def c2240trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffffe0fcfcfe3cfbf3e33f8ffe
noncomputable def c2240trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c2240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c2240trl c2240trr
noncomputable def c2240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2240tl c2240tr
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2240t⟩
theorem c2240tll_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tll.values = true := by
  decide +kernel
theorem c2240tlr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tlr.values = true := by
  decide +kernel
theorem c2240tl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2240tll c2240tlr (by decide +kernel) c2240tll_closed c2240tlr_closed
theorem c2240trl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240trl.values = true := by
  decide +kernel
theorem c2240trr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240trr.values = true := by
  decide +kernel
theorem c2240tr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c2240trl c2240trr (by decide +kernel) c2240trl_closed c2240trr_closed
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2240tl c2240tr (by decide +kernel) c2240tl_closed c2240tr_closed
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 553373297
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00ccfef3f8c3e30cbc3203f8cfd30f7c3df0c4030f0c3c0c03c7cfd
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 1193373297
noncomputable def c2242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0f4cfdf3f7c3100c3c30f0300f1
noncomputable def c2242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefffbcfef3c8c3e33f83fe
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2242t⟩
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tl.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tr.values = true := by
  decide +kernel
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 233373497
noncomputable def c2243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f4cfdf3f7c3100c3c30f0f00f1
noncomputable def c2243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030ff8ffefff8cfe33cbcf230fbcfe
noncomputable def c2243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2243tl c2243tr
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2243t⟩
theorem c2243tl_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tl.values = true := by
  decide +kernel
theorem c2243tr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tr.values = true := by
  decide +kernel
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2243tl c2243tr (by decide +kernel) c2243tl_closed c2243tr_closed
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 1513397217
noncomputable def c2244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032f0cbc3d33f7cfd03c4cf100c3030f0c7cf1
noncomputable def c2244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cffefffbc0333fbcfef3c8c3ef0f83fe
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2244t⟩
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tl.values = true := by
  decide +kernel
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tr.values = true := by
  decide +kernel
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 14313397217
noncomputable def c2245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfdc0c80f100c3c30f0c7c3d
noncomputable def c2245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ffbffef00fcfef3c8c3e33f83fe
noncomputable def c2245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2245tl c2245tr
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2245t⟩
theorem c2245tl_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tl.values = true := by
  decide +kernel
theorem c2245tr_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tr.values = true := by
  decide +kernel
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2245tl c2245tr (by decide +kernel) c2245tl_closed c2245tr_closed
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 425397337
noncomputable def c2246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc03f0c8c3e33fbc3103c4c0c00c000cf033c3d
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2246t⟩
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  decide +kernel
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 425397377
noncomputable def c2247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc03f0f803e30f8cfef0f7c3103c7c0c00c0c0c30c7c32
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2247t⟩
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  decide +kernel
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 425397577
noncomputable def c2248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef00c0fef0c8c3e33f80f130f7c3c00c0c3cf0c7c3d
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2248t⟩
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  decide +kernel
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 4585397217
noncomputable def c2249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfdc0c80f100c3c30f0c7c3d
noncomputable def c2249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3ffbffef0cfcfef3c8c3e33f83fe
noncomputable def c2249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2249tl c2249tr
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2249t⟩
theorem c2249tl_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tl.values = true := by
  decide +kernel
theorem c2249tr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tr.values = true := by
  decide +kernel
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2249tl c2249tr (by decide +kernel) c2249tl_closed c2249tr_closed
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 1065397337
noncomputable def c2250tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001a90ca04abac6d1b642aea0026d90abaa6d1b6401560000a04002c6dad2c015604db5500005b5a914000000006000006b52180000a9b6b4b0055da36d54
noncomputable def c2250tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x175c81368eb5d7368da3acab6c6da7ea01576d3ead8ab6a6da7ea5d72000120c002800058e000bad49638055db5a6c92aea9b6b2f4abac6dacbd2aca0000e080558007a96
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737257983133) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2dad46da4db568d809b6b528da29b440048000), (unpackWindows 4 3 5 0x2aea02ac0028000), c2250t⟩
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tl.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tr.values = true := by
  decide +kernel
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737257983133) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 1065397377
noncomputable def c2251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4cf1f3c7c3100c0cccf3300f1
noncomputable def c2251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8f3e30fbc3e0cfbf3e
noncomputable def c2251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2251tl c2251tr
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2251t⟩
theorem c2251tl_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tl.values = true := by
  decide +kernel
theorem c2251tr_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tr.values = true := by
  decide +kernel
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2251tl c2251tr (by decide +kernel) c2251tl_closed c2251tr_closed
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 1321413397
noncomputable def c2252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f0c40f10fc4ccc00c00f0c3c3ccc
noncomputable def c2252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3ccfef0f7c3230fbcfe
noncomputable def c2252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2252tl c2252tr
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2252t⟩
theorem c2252tl_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tl.values = true := by
  decide +kernel
theorem c2252tr_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tr.values = true := by
  decide +kernel
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2252tl c2252tr (by decide +kernel) c2252tl_closed c2252tr_closed
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 2601413397
noncomputable def c2253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff3f8c3e33f830ff0f40f1c3c7ccc00c0cccf0c7c32
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2253t⟩
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  decide +kernel
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 10281413397
noncomputable def c2254tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c31f0c4fcc00c0cccf333fcc
noncomputable def c2254tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcbcfdfff7c3d03c7cf1ffc7f3d
noncomputable def c2254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2254tll c2254tlr
noncomputable def c2254trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30f83f2fcc80f2f3cbff2
noncomputable def c2254trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cffefcf8cfef3fbffe
noncomputable def c2254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2254trl c2254trr
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2254t⟩
theorem c2254tll_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tll.values = true := by
  decide +kernel
theorem c2254tlr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tlr.values = true := by
  decide +kernel
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2254tll c2254tlr (by decide +kernel) c2254tll_closed c2254tlr_closed
theorem c2254trl_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254trl.values = true := by
  decide +kernel
theorem c2254trr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254trr.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2254trl c2254trr (by decide +kernel) c2254trl_closed c2254trr_closed
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 15401413397
noncomputable def c2255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfccfe30fbc3ef3fbc3d33c7cf1f0c40303333ccc03c7c32
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2255t⟩
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  decide +kernel
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 2601413597
noncomputable def c2256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03d303f4f031003c40ff13c3f033fc000c033f003fc03ffc
noncomputable def c2256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf03f3cf0fe0cff83ffe3fff7f03200ff4f3fd03ff4303e
noncomputable def c2256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2256tl c2256tr
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2256t⟩
theorem c2256tl_closed : every (GhostNGram.checkLocal c2256M c2256S 2) c2256tl.values = true := by
  decide +kernel
theorem c2256tr_closed : every (GhostNGram.checkLocal c2256M c2256S 2) c2256tr.values = true := by
  decide +kernel
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 2) c2256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2256tl c2256tr (by decide +kernel) c2256tl_closed c2256tr_closed
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 10281413597
noncomputable def c2257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4ffc00c0cfcf3f3ffc
noncomputable def c2257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcfdfff7c3df3c4ff1ffc7f3d
noncomputable def c2257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2257tll c2257tlr
noncomputable def c2257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f83f2fcc80f2f3cbff2
noncomputable def c2257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffefcf8cfef3fbffe
noncomputable def c2257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2257trl c2257trr
noncomputable def c2257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2257tl c2257tr
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2257t⟩
theorem c2257tll_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tll.values = true := by
  decide +kernel
theorem c2257tlr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tlr.values = true := by
  decide +kernel
theorem c2257tl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2257tll c2257tlr (by decide +kernel) c2257tll_closed c2257tlr_closed
theorem c2257trl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257trl.values = true := by
  decide +kernel
theorem c2257trr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257trr.values = true := by
  decide +kernel
theorem c2257tr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2257trl c2257trr (by decide +kernel) c2257trl_closed c2257trr_closed
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2257tl c2257tr (by decide +kernel) c2257tl_closed c2257tr_closed
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 14121413597
noncomputable def c2258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe30f8cfe0ffc0f1f0f7cfc00c0cfcf0c7c32
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2258t⟩
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  decide +kernel
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 16681413597
noncomputable def c2259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe30f8cfe0ffc0f1f0f7cfc00c0cfcf0c7c32
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2259t⟩
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  decide +kernel
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 21801413597
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f400f103fc7f03d0cff03ffc000c00ff03c3f0f031
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0cff83ffe0cffc303e03ff4fffdfc0c8f0fe
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 1321437337
noncomputable def c2261tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x766198542a5d986615000702198542a5c086615169702198544ad30cc32e0a9b000084c000000006000004330cb801530cc32e169b000084c
noncomputable def c2261tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5a560866a95696800099d000a0866a94a958219aa50000000ca040006619281015200433612b48010cd801520000a04a96800099d
noncomputable def c2261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1552469301332) c2261tll c2261tlr
noncomputable def c2261trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800048e0152001da592b4e6195c12a4a0000e096958000382015208657052b482195c12a579866a95695e619aa54ad20001704054e6195c1
noncomputable def c2261trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4ad2004ecdc054c33572f4ad30cd5cbc0548013b372a570cc1399695c3304e62a56004139969580104e6000b0cc13980004335717
noncomputable def c2261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1285403211438) c2261trl c2261trr
noncomputable def c2261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778148517) c2261tl c2261tr
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x661904330cc00080000), (unpackWindows 6 3 5 0x1695952b4ad202a40028000), c2261t⟩
theorem c2261tll_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tll.values = true := by
  decide +kernel
theorem c2261tlr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tlr.values = true := by
  decide +kernel
theorem c2261tl_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1552469301332) c2261tll c2261tlr (by decide +kernel) c2261tll_closed c2261tlr_closed
theorem c2261trl_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261trl.values = true := by
  decide +kernel
theorem c2261trr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261trr.values = true := by
  decide +kernel
theorem c2261tr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1285403211438) c2261trl c2261trr (by decide +kernel) c2261trl_closed c2261trr_closed
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778148517) c2261tl c2261tr (by decide +kernel) c2261tl_closed c2261tr_closed
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 5545437217
noncomputable def c2262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4cf1f3c40f100c3030f0c70f1
noncomputable def c2262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fcfe30fbc3e33f8003
noncomputable def c2262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2262tl c2262tr
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2262t⟩
theorem c2262tl_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tl.values = true := by
  decide +kernel
theorem c2262tr_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tr.values = true := by
  decide +kernel
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2262tl c2262tr (by decide +kernel) c2262tl_closed c2262tr_closed
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 6185437217
noncomputable def c2263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7c3100c00f0c3c00f1
noncomputable def c2263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333ccfef0f7c3230fbcfe
noncomputable def c2263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2263tl c2263tr
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2263t⟩
theorem c2263tl_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tl.values = true := by
  decide +kernel
theorem c2263tr_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tr.values = true := by
  decide +kernel
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2263tl c2263tr (by decide +kernel) c2263tl_closed c2263tr_closed
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 7721437237
noncomputable def c2264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fc33c3103c430c00c00f0c3c0f0c
noncomputable def c2264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcfe333cc3effc7c3df0c8cfe
noncomputable def c2264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2264tl c2264tr
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2264t⟩
theorem c2264tl_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tl.values = true := by
  decide +kernel
theorem c2264tr_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tr.values = true := by
  decide +kernel
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2264tl c2264tr (by decide +kernel) c2264tl_closed c2264tr_closed
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 7721437257
noncomputable def c2265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff3f8ccf30fbc3df0c8cfe03c7f0cf0c730c00c030c3c330f1
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2265t⟩
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265t.values = true := by
  decide +kernel
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 7721437277
noncomputable def c2266tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4f0c00c03300c33f0c
noncomputable def c2266tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2fff7c32fccbcfdf0f7f3d33f4ffd
noncomputable def c2266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2266tll c2266tlr
noncomputable def c2266trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cf8ff2f3c83f2cfcbff2
noncomputable def c2266trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fffef3f83fe3ff8ccf
noncomputable def c2266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2266trl c2266trr
noncomputable def c2266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2266tl c2266tr
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2266t⟩
theorem c2266tll_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tll.values = true := by
  decide +kernel
theorem c2266tlr_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tlr.values = true := by
  decide +kernel
theorem c2266tl_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2266tll c2266tlr (by decide +kernel) c2266tll_closed c2266tlr_closed
theorem c2266trl_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266trl.values = true := by
  decide +kernel
theorem c2266trr_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266trr.values = true := by
  decide +kernel
theorem c2266tr_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2266trl c2266trr (by decide +kernel) c2266trl_closed c2266trr_closed
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2266tl c2266tr (by decide +kernel) c2266tl_closed c2266tr_closed
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 7721437337
noncomputable def c2267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff7f3df3f7ff103c7cf1f0f7c313c33f0cf0300300030c0c0c33f31
noncomputable def c2267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffffbcfe3ff8ccffcfbc3e3cfbff2fccbcf230f8cfe
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2267t⟩
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tl.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tr.values = true := by
  decide +kernel
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 7721437377
noncomputable def c2268tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c313cc7f0c00c030c3c30c31
noncomputable def c2268tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbffd00cbf3df3c7ff1f0f7cfd
noncomputable def c2268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2268tll c2268tlr
noncomputable def c2268trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbff203cbcf20fc803e
noncomputable def c2268trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffe33fbcfe3ff8ccf
noncomputable def c2268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2268trl c2268trr
noncomputable def c2268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2268tl c2268tr
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2268t⟩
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
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2268trl c2268trr (by decide +kernel) c2268trl_closed c2268trr_closed
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2268tl c2268tr (by decide +kernel) c2268tl_closed c2268tr_closed
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 7721437397
noncomputable def c2269tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4f3313fcc4f031000c0330c0fc30fc31
noncomputable def c2269tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0cbf3fdffff7f0fdff0f7f33dffcf7fcfd
noncomputable def c2269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c2269tll c2269tlr
noncomputable def c2269trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fbfff20c0fbfcf2fcccbff32fc3cbf3f2
noncomputable def c2269trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3c0c0f3f3f8f3fe3fff8f0cf
noncomputable def c2269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c2269trl c2269trr
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2269t⟩
theorem c2269tll_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269tll.values = true := by
  decide +kernel
theorem c2269tlr_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269tlr.values = true := by
  decide +kernel
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c2269tll c2269tlr (by decide +kernel) c2269tll_closed c2269tlr_closed
theorem c2269trl_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269trl.values = true := by
  decide +kernel
theorem c2269trr_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269trr.values = true := by
  decide +kernel
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c2269trl c2269trr (by decide +kernel) c2269trl_closed c2269trr_closed
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 7721437457
noncomputable def c2270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fcfe333fc3ef0c8c3e33fbcf103c4cf1fcf00300cf0f3cf0c7c3d
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2270t⟩
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  decide +kernel
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 7721437477
noncomputable def c2271tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4f3c00c03300cf3f3c
noncomputable def c2271tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbffdf0cbcfdf0f7f3d33f4ffd
noncomputable def c2271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2271tll c2271tlr
noncomputable def c2271trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f3efcf8c3ef3c8ff2ffcbc3e
noncomputable def c2271trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf0ff8ffefffbccf
noncomputable def c2271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2271trl c2271trr
noncomputable def c2271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2271tl c2271tr
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2271t⟩
theorem c2271tll_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tll.values = true := by
  decide +kernel
theorem c2271tlr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tlr.values = true := by
  decide +kernel
theorem c2271tl_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2271tll c2271tlr (by decide +kernel) c2271tll_closed c2271tlr_closed
theorem c2271trl_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271trl.values = true := by
  decide +kernel
theorem c2271trr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271trr.values = true := by
  decide +kernel
theorem c2271tr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2271trl c2271trr (by decide +kernel) c2271trl_closed c2271trr_closed
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2271tl c2271tr (by decide +kernel) c2271tl_closed c2271tr_closed
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 7721437537
noncomputable def c2272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00c00f00fc0f3c
noncomputable def c2272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c43f1ffc7f313ff3ffcf0c40f1
noncomputable def c2272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2272tll c2272tlr
noncomputable def c2272trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0fbf32f3f7ffdf0cbcf2
noncomputable def c2272trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffe33fbcfe3ff8ccf
noncomputable def c2272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2272trl c2272trr
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2272t⟩
theorem c2272tll_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tll.values = true := by
  decide +kernel
theorem c2272tlr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tlr.values = true := by
  decide +kernel
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2272tll c2272tlr (by decide +kernel) c2272tll_closed c2272tlr_closed
theorem c2272trl_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272trl.values = true := by
  decide +kernel
theorem c2272trr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272trr.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2272trl c2272trr (by decide +kernel) c2272trl_closed c2272trr_closed
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 7721437577
noncomputable def c2273tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4f3c00c03300cf3f3c
noncomputable def c2273tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbffdf0cbf3d30f7c3d3cf7cfd
noncomputable def c2273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2273tll c2273tlr
noncomputable def c2273trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcf8c3ef3c83f2ffcbc3e
noncomputable def c2273trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c0cff3f8ffefff8ccf
noncomputable def c2273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2273trl c2273trr
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2273t⟩
theorem c2273tll_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tll.values = true := by
  decide +kernel
theorem c2273tlr_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tlr.values = true := by
  decide +kernel
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2273tll c2273tlr (by decide +kernel) c2273tll_closed c2273tlr_closed
theorem c2273trl_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273trl.values = true := by
  decide +kernel
theorem c2273trr_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273trr.values = true := by
  decide +kernel
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2273trl c2273trr (by decide +kernel) c2273trl_closed c2273trr_closed
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 7721437597
noncomputable def c2274tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32bc8276ac401520000a072bcbaaeaac2a736abaab32bcdaaeaac000aeabaa900028276aa4000000006000003aae18000016ab8600a9cbaaeaac
noncomputable def c2274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1795ced5cb94e56004f365795d5d5cb901533b572e5395ced5cb9cc5a0002674054d5d5cb90000000ca0400055c32812a5a0002675395d5d5cb9
noncomputable def c2274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1621484372609) c2274tll c2274tlr
noncomputable def c2274trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32bcbaae5d62a736ab97597988007696caf20002338a9cbaae5d6000aeab9238002daae48e2a4a0000e0b3128000382000a00012380548007696
noncomputable def c2274trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1395ced57675e573b55d9c054d5d57674e575755d9d795d5d576700013b55c5c0548013b372a7209d975b2bc82765d600015755c5d7988013b37
noncomputable def c2274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486669006294) c2274trl c2274trr
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620679146713) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x9da76ad5d500276ab9d570000), (unpackWindows 8 3 5 0xcaf254e5798af2b4e5602a40028000), c2274t⟩
theorem c2274tll_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tll.values = true := by
  decide +kernel
theorem c2274tlr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlr.values = true := by
  decide +kernel
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1621484372609) c2274tll c2274tlr (by decide +kernel) c2274tll_closed c2274tlr_closed
theorem c2274trl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trl.values = true := by
  decide +kernel
theorem c2274trr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trr.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486669006294) c2274trl c2274trr (by decide +kernel) c2274trl_closed c2274trr_closed
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620679146713) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 9001437217
noncomputable def c2275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff7f0320c3f43cfd0cff400f1fc0f40331000c0f03103cc4333d
noncomputable def c2275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf03f3c0ffe3c33c0ccf0c0f8f0fe0f3c833f20ffc803fe
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2275t⟩
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275tl.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275tr.values = true := by
  decide +kernel
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 11945437217
noncomputable def c2276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fbff230fbf32fff7c32f3cbf3dffc7c3d03c4030f0c7f31f3c7cfd
noncomputable def c2276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0f0c3cf0f333cc0f000c00f3ffbf3e33fbcfefffbc0f
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2276t⟩
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tl.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tr.values = true := by
  decide +kernel
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 12585437217
noncomputable def c2277tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf10fc7f3100c00f0f0c40f1
noncomputable def c2277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcf2ffcbc32fcf7cfdfff7f32
noncomputable def c2277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2277tll c2277tlr
noncomputable def c2277trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffe00cfcfe3cfbf3e33f8ffe
noncomputable def c2277trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c2277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2277trl c2277trr
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2277t⟩
theorem c2277tll_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tll.values = true := by
  decide +kernel
theorem c2277tlr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tlr.values = true := by
  decide +kernel
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2277tll c2277tlr (by decide +kernel) c2277tll_closed c2277tlr_closed
theorem c2277trl_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277trl.values = true := by
  decide +kernel
theorem c2277trr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277trr.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2277trl c2277trr (by decide +kernel) c2277trl_closed c2277trr_closed
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 14121437337
noncomputable def c2278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fccfef0c8c3ef3fbc3103c4c0c00c000cf033c3d
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2278t⟩
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  decide +kernel
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 14121437437
noncomputable def c2279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c2279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfef0c8c3e33f8cff
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2279t⟩
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tl.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tr.values = true := by
  decide +kernel
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 14121437537
noncomputable def c2280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff3c3133f3cfc00c03f0f0f03fc
noncomputable def c2280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffe33ffcff30f8cfef3f7ffdf0cbcfe
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2280t⟩
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tl.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tr.values = true := by
  decide +kernel
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
