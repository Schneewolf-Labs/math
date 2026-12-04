import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c2164M : Machine 4 := unpackMachine4 15173509207
noncomputable def c2164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df034f31f0c4331fcc70c000c7c0000030000300c31
noncomputable def c2164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fcf0ef03830efc3bcf2003bc32f334c3233c8c0e
noncomputable def c2164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2164tl c2164tr
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2164t⟩
theorem c2164tl_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tl.values = true := by
  decide +kernel
theorem c2164tr_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tr.values = true := by
  decide +kernel
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2164tl c2164tr (by decide +kernel) c2164tl_closed c2164tr_closed
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 16453509207
noncomputable def c2165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0cc4f31fcc403100000c0c303c31
noncomputable def c2165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3c3bf0ef0cfcf230cbc3233c830e
noncomputable def c2165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2165tl c2165tr
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2165t⟩
theorem c2165tl_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tl.values = true := by
  decide +kernel
theorem c2165tr_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tr.values = true := by
  decide +kernel
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2165tl c2165tr (by decide +kernel) c2165tl_closed c2165tr_closed
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 17733509207
noncomputable def c2166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3cc7f31333403100000c0c300331
noncomputable def c2166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fff0ef0cc30ef0c8cf2f3c8f0e
noncomputable def c2166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2166tl c2166tr
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2166t⟩
theorem c2166tl_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tl.values = true := by
  decide +kernel
theorem c2166tr_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tr.values = true := by
  decide +kernel
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2166tl c2166tr (by decide +kernel) c2166tl_closed c2166tr_closed
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 1096709207
noncomputable def c2167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc0e0c3b30e03c4ccd0000031c0c4c32
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2167t⟩
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  decide +kernel
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 2379909207
noncomputable def c2168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0c4ccdf337031000300000c4c31
noncomputable def c2168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303ff0ef0cf30e03cb0f20c38f0e
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2168t⟩
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tl.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tr.values = true := by
  decide +kernel
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 15179909207
noncomputable def c2169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c803cd03f3400320c03400cd00000f000000c430cd
noncomputable def c2169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc30f30cfcc3ff300c38303303cc800f200038f033
noncomputable def c2169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2169tl c2169tr
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2169t⟩
theorem c2169tl_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169tl.values = true := by
  decide +kernel
theorem c2169tr_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169tr.values = true := by
  decide +kernel
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2169tl c2169tr (by decide +kernel) c2169tl_closed c2169tr_closed
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 2383109207
noncomputable def c2170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c03ccce0c3b30ef0cf3f1333703100000310fc4c32
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2170t⟩
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  decide +kernel
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 8783109207
noncomputable def c2171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30e0cc8f3200c83cd3f34c3203343f10034f000000c0000c4ccd
noncomputable def c2171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfffcc3f33fcf00f33cff3303cfc333f38c333ccfcf3
noncomputable def c2171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2171tl c2171tr
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2171t⟩
theorem c2171tl_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tl.values = true := by
  decide +kernel
theorem c2171tr_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tr.values = true := by
  decide +kernel
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2171tl c2171tr (by decide +kernel) c2171tl_closed c2171tr_closed
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 15183109207
noncomputable def c2172t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc03f00c3830ce3c0ccc00d0c334003100003300000fc43032
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2172t⟩
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172t.values = true := by
  decide +kernel
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 21583109207
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30e0cc8f3200c83cd3f34c3203343f10c34fc00000cc000c4ccd
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ffffcc3f33fcf03f33cff3303cfc333f38c333ccfcf3
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 1109509207
noncomputable def c2174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffcc30ef0cff333f34c3200000313334f32
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2174t⟩
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  decide +kernel
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 1112709207
noncomputable def c2175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffcc30ef0cff333f34c3200000313334f32
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2175t⟩
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  decide +kernel
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 2399109207
noncomputable def c2176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8fcd30c80f1000030000c4ccd
noncomputable def c2176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3ffcfc330c38f0e00cff33
noncomputable def c2176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2176tl c2176tr
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2176t⟩
theorem c2176tl_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tl.values = true := by
  decide +kernel
theorem c2176tr_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tr.values = true := by
  decide +kernel
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2176tl c2176tr (by decide +kernel) c2176tl_closed c2176tr_closed
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 8799109207
noncomputable def c2177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf3ffcfc333c38033fcccc0e30c8f32333400000c40f13f3430e
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2177t⟩
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  decide +kernel
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 1128709207
noncomputable def c2178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfbc330cfbc32f0f8f3ef337cf13337c31000003133c4c32
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2178t⟩
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  decide +kernel
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 2411909207
noncomputable def c2179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ff3ef0cc33e33cbcf23cf8c323337ccd30c4000c000031f0c7c32
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2179t⟩
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  decide +kernel
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 15211909207
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c8c0d0003c0000c7c0d
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3cfbf3ef0cfc3ef3c803e30f833e
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 10101509207
noncomputable def c2181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c8ccd3f34c320cc4c0d00000c000c4f0d
noncomputable def c2181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf300f833ef0cfff3
noncomputable def c2181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2181tl c2181tr
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2181t⟩
theorem c2181tl_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tl.values = true := by
  decide +kernel
theorem c2181tr_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tr.values = true := by
  decide +kernel
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2181tl c2181tr (by decide +kernel) c2181tl_closed c2181tr_closed
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 22901509207
noncomputable def c2182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23f34c323cc833100000c000c4ccd
noncomputable def c2182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf30cfbc33fccfff3
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2182t⟩
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tl.values = true := by
  decide +kernel
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tr.values = true := by
  decide +kernel
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 15227909207
noncomputable def c2183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34c0d3c34ccdf303fc00003c00fc00031
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cffcf3ffccc3f0cfbc333cc80f200fbf33
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2183t⟩
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tl.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 8831109207
noncomputable def c2184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8fcd30c83f1000030000c4ccd
noncomputable def c2184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcf3ffcff3333f8ffef0cc0f3
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2184t⟩
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tl.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tr.values = true := by
  decide +kernel
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 2370317207
noncomputable def c2185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc7c310cc4f31c30003100030000300c31
noncomputable def c2185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f33cbcf2f334c32f0cbc33
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2185t⟩
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tl.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tr.values = true := by
  decide +kernel
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 3653517207
noncomputable def c2186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0c40f1c3c7031000300000c4c31
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc3330cbc32303830f
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2186t⟩
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tl.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 3685517207
noncomputable def c2187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3cc3230fbc3303c4c0d0003c0000c4ccd
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2187t⟩
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  decide +kernel
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 4933517207
noncomputable def c2188tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc40031c00c4ccc000000c0c0f0303ccc0
noncomputable def c2188tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c7ccf10f3c70cf13ccc7f331033c4ccf1
noncomputable def c2188tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c2188tlll c2188tllr
noncomputable def c2188tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333340ccdc333430cdff3c4c0cdf033730cd
noncomputable def c2188tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cbc0320c0cbfccd0f3373ccd3f334c032
noncomputable def c2188tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c2188tlrl c2188tlrr
noncomputable def c2188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c2188tll c2188tlr
noncomputable def c2188trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cb0cf2333cbf0f2303cbc0f23c3c80cf2
noncomputable def c2188trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf30333c0ccf30eff3c8330eccc3bf30e
noncomputable def c2188trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2188trll c2188trlr
noncomputable def c2188trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03ff3330c03f333330ccfc3330ccccf333
noncomputable def c2188trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3f330f3cc3fc30f00c3f030f30c3c330f
noncomputable def c2188trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c2188trrl c2188trrr
noncomputable def c2188tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c2188trl c2188trr
noncomputable def c2188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c2188tl c2188tr
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2188t⟩
theorem c2188tlll_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tlll.values = true := by
  decide +kernel
theorem c2188tllr_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tllr.values = true := by
  decide +kernel
theorem c2188tll_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c2188tlll c2188tllr (by decide +kernel) c2188tlll_closed c2188tllr_closed
theorem c2188tlrl_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tlrl.values = true := by
  decide +kernel
theorem c2188tlrr_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tlrr.values = true := by
  decide +kernel
theorem c2188tlr_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c2188tlrl c2188tlrr (by decide +kernel) c2188tlrl_closed c2188tlrr_closed
theorem c2188tl_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c2188tll c2188tlr (by decide +kernel) c2188tll_closed c2188tlr_closed
theorem c2188trll_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188trll.values = true := by
  decide +kernel
theorem c2188trlr_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188trlr.values = true := by
  decide +kernel
theorem c2188trl_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2188trll c2188trlr (by decide +kernel) c2188trll_closed c2188trlr_closed
theorem c2188trrl_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188trrl.values = true := by
  decide +kernel
theorem c2188trrr_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188trrr.values = true := by
  decide +kernel
theorem c2188trr_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c2188trrl c2188trrr (by decide +kernel) c2188trrl_closed c2188trrr_closed
theorem c2188tr_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c2188trl c2188trr (by decide +kernel) c2188trl_closed c2188trr_closed
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c2188tl c2188tr (by decide +kernel) c2188tl_closed c2188tr_closed
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 4965517207
noncomputable def c2189tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa00268b4000369d2810001da74a05d3d0009a1d01734eb614005ca69d8500000000040005cb5ad8500173d6b61400000002281
noncomputable def c2189tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x700099d2000b4ec2d95d3d0000382000a0001628002b5b0b65001dd6b693400753ada4d001c9a76934002f5b0b65
noncomputable def c2189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1935333965) c2189tll c2189tlr
noncomputable def c2189trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36167179e8e000120c0558000483000004d1c5c002f5b4cf6001dd6c276800753b09da000ad6d33d8002d3b4cf6
noncomputable def c2189trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe98134eeb03a7d6b5b0c0e9d3ad6c303a69a75b0c00053b4ebb03a6000349c00035b4ebb0001d6d3aec0e9b5ad6c3
noncomputable def c2189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 123823895) c2189trl c2189trr
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1935346138) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x269da769d6d1ada0134a761d6c1ad853adeb5ad6b40048000), (unpackWindows 5 3 5 0x3a7a03a600380028000), c2189t⟩
theorem c2189tll_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tll.values = true := by
  decide +kernel
theorem c2189tlr_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tlr.values = true := by
  decide +kernel
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1935333965) c2189tll c2189tlr (by decide +kernel) c2189tll_closed c2189tlr_closed
theorem c2189trl_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189trl.values = true := by
  decide +kernel
theorem c2189trr_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189trr.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 123823895) c2189trl c2189trr (by decide +kernel) c2189trl_closed c2189trr_closed
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1935346138) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 8770317207
noncomputable def c2190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff30c3fc33fccfcf33f34c3200000313334f32
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2190t⟩
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190t.values = true := by
  decide +kernel
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 10050317207
noncomputable def c2191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff30c3fc33fccfcf33f34c3200000313334f32
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2191t⟩
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  decide +kernel
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 11333517207
noncomputable def c2192tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc403130c7c31cc030c000030000c033c0
noncomputable def c2192tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc803230cbc32f334fcd03c40cd3337fcd
noncomputable def c2192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2192tll c2192tlr
noncomputable def c2192trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff0e30cfc33303bc0ef3cbff20038f0e
noncomputable def c2192trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0ffccfcf3ffcc30f
noncomputable def c2192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2192trl c2192trr
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2192t⟩
theorem c2192tll_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tll.values = true := by
  decide +kernel
theorem c2192tlr_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tlr.values = true := by
  decide +kernel
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2192tll c2192tlr (by decide +kernel) c2192tll_closed c2192tlr_closed
theorem c2192trl_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192trl.values = true := by
  decide +kernel
theorem c2192trr_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192trr.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2192trl c2192trr (by decide +kernel) c2192trl_closed c2192trr_closed
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 11365517207
noncomputable def c2193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcd00c80cd3034f0d3337fc000c7f000003c00f3000f1
noncomputable def c2193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30ffccfcf3ffcfc330cccf3e3cc8c3e30ccf33
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2193t⟩
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tl.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tr.values = true := by
  decide +kernel
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 12613517207
noncomputable def c2194tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c31f0c70c00003000cc033c0
noncomputable def c2194tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8c32f0c8fcd03c4ccdf337fcd
noncomputable def c2194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2194tll c2194tlr
noncomputable def c2194trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fcccf0ef3cbff23038033
noncomputable def c2194trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30f003cc0ff03cf0f
noncomputable def c2194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2194trl c2194trr
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2194t⟩
theorem c2194tll_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tll.values = true := by
  decide +kernel
theorem c2194tlr_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tlr.values = true := by
  decide +kernel
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2194tll c2194tlr (by decide +kernel) c2194tll_closed c2194tlr_closed
theorem c2194trl_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194trl.values = true := by
  decide +kernel
theorem c2194trr_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194trr.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2194trl c2194trr (by decide +kernel) c2194trl_closed c2194trr_closed
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 12645517207
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f340f13034f0df303fc00003c00fc00031
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcf3ffcc00f00cfc333cc8c3e3cfbf33
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 15173517207
noncomputable def c2196tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c03ff003cc00c300f0c03f300330033c00cc0000000c00030c003f00
noncomputable def c2196tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f334f3cd0c334f0cd0f334030d0cc3400f10c0c43c31030343f0d
noncomputable def c2196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c2196tll c2196tlr
noncomputable def c2196trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc333f0ccf0330f0380033fc0ccf3323fcc83c320c0c8f0323f0c8300e
noncomputable def c2196trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc3f3ffffcc0c3f00cfff0f3ff3ccff333cccff333ffccff3f3
noncomputable def c2196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261171) c2196trl c2196trr
noncomputable def c2196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c2196tl c2196tr
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2196t⟩
theorem c2196tll_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tll.values = true := by
  decide +kernel
theorem c2196tlr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tlr.values = true := by
  decide +kernel
theorem c2196tl_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c2196tll c2196tlr (by decide +kernel) c2196tll_closed c2196tlr_closed
theorem c2196trl_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196trl.values = true := by
  decide +kernel
theorem c2196trr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196trr.values = true := by
  decide +kernel
theorem c2196tr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261171) c2196trl c2196trr (by decide +kernel) c2196trl_closed c2196trr_closed
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c2196tl c2196tr (by decide +kernel) c2196tl_closed c2196tr_closed
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 15176717207
noncomputable def c2197tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x55c4400924a005711008492807156400084a015711008352587156400024a0057110024928055c44008d496000110001d25815c44008d496152df00000808000000000080152df0000020054b7c00002080571100835258
noncomputable def c2197tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x571281b54e5c55c4a06d53900571b39b54e457150083562d55c54020d58b5c55c6ce6d53915c54008d58b400004a06ce1500014000758b400004a01c501000000002140400006ce1c50100001b39b385557150023562d
noncomputable def c2197tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 377205511459456) c2197tlll c2197tllr
noncomputable def c2197tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x15c540092819557150024a06500571281b3954015c6ce6ce5571571b39b3955c55c4a06ce550057084928114015c0924a0457157024928114015c20d4a0450057023528115c55c08d4a0457157083528115c55c2124a045
noncomputable def c2197tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x7157084925604000500000b0a7157024925605c55c20d495810057024925604015c212495817157023525605c55c007495810057023525605c54b0002207d55c5402128195c54b0000a07d0057001d25604015c20d49581
noncomputable def c2197tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95747714621541) c2197tlrl c2197tlrr
noncomputable def c2197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7643205) c2197tll c2197tlr
noncomputable def c2197trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x15c5402122d29571500848b4a15c5400922d28571500834b4a55c54020d2d29571500248b4a15c54008d2d2857150001cb4a55c5400072d28000535281c1e0001606ce707800051d281c1e0001524a07079571500234b4a
noncomputable def c2197trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x74a01c0c00000075911700000e6ce1c0d571549281c6e0052c00001c0c000081b3870355c54d4a071b957151d281c6e15c54d4a071b9571581b39c6e55c54e6ce71b8571581b39c6e15c5474a071b8571549281c6e
noncomputable def c2197trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95748674002030) c2197trll c2197trlr
noncomputable def c2197trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x57024a0455dc55c09281157005708356455c015c08d59157715702356455dc55c20d591577152c0002352dc54b00009f377152c00087cdc57150088192f15c5400a064bd57150028192f55c54022064bdc54b00020d4b
noncomputable def c2197trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x571549281b7355c5524a06dcd571535281b7300014d4a06dcc571535281b730001524a06dcc000581b39b7315c5606ce6dcc571539b39b737157084a0455c000539b39b7355c54e6ce6dcd571581b39b73
noncomputable def c2197trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1495204893015) c2197trrl c2197trrr
noncomputable def c2197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 498400889937695) c2197trl c2197trr
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22442908702) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 6 0x49280d4a01d281281b6ce6c849209248835208d48021200748009281b38e6ce00834008d000200007000080000), (unpackWindows 7 3 6 0x1c55c00571571515c55c54b000140000), c2197t⟩
theorem c2197tlll_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tlll.values = true := by
  decide +kernel
theorem c2197tllr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tllr.values = true := by
  decide +kernel
theorem c2197tll_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 377205511459456) c2197tlll c2197tllr (by decide +kernel) c2197tlll_closed c2197tllr_closed
theorem c2197tlrl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tlrl.values = true := by
  decide +kernel
theorem c2197tlrr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tlrr.values = true := by
  decide +kernel
theorem c2197tlr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95747714621541) c2197tlrl c2197tlrr (by decide +kernel) c2197tlrl_closed c2197tlrr_closed
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7643205) c2197tll c2197tlr (by decide +kernel) c2197tll_closed c2197tlr_closed
theorem c2197trll_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trll.values = true := by
  decide +kernel
theorem c2197trlr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trlr.values = true := by
  decide +kernel
theorem c2197trl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95748674002030) c2197trll c2197trlr (by decide +kernel) c2197trll_closed c2197trlr_closed
theorem c2197trrl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trrl.values = true := by
  decide +kernel
theorem c2197trrr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trrr.values = true := by
  decide +kernel
theorem c2197trr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1495204893015) c2197trrl c2197trrr (by decide +kernel) c2197trrl_closed c2197trrr_closed
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 498400889937695) c2197trl c2197trr (by decide +kernel) c2197trl_closed c2197trr_closed
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22442908702) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 15179917207
noncomputable def c2198tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8a04babc210878d4fb08421e0babae108782eae78421e353e9e10878d4fab8421e0bab9d70878d4fb082e14353e80f0878d4fa782e1400000000100001e001e14353e80eb850d4fab82e140babc170878
noncomputable def c2198tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xba9c210f752ea705c3dd4ba99e10f7501750843d7405d420ba4d0174b843d74ba99d70f750174782e93400000f0f3d017403ae93400043d961500010f1ca040002e99615000a001e89405d2e0ba4d
noncomputable def c2198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106459777) c2198tll c2198tlr
noncomputable def c2198trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf47970001ecb0e0c0001e1e38301520000e0c05d2e109fa017508427e8000532c383017403c27e805d2e999b201750f666c80029e1ed1e000b4cb3478002fb2cd1e000b087b47805d1e109fa
noncomputable def c2198trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2c21eceb000a75d33ac002c174ceb2ea6787bb9cba99d74ee72ea705d3b9cba9c21eee70174b87af3cba9ae105c32ea7084170cba9c1705c32ea603c170cba99d705c32ea6784170c05d421ebcf
noncomputable def c2198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 801414084035) c2198trl c2198trr
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089802) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0x843c787a1ecae9982e875d21082e103c2105c0eb800f0f6594cb2105ae0b3c1603ac0038000), (unpackWindows 4 3 5 0x1745d4c0028000), c2198t⟩
theorem c2198tll_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tll.values = true := by
  decide +kernel
theorem c2198tlr_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tlr.values = true := by
  decide +kernel
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106459777) c2198tll c2198tlr (by decide +kernel) c2198tll_closed c2198tlr_closed
theorem c2198trl_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198trl.values = true := by
  decide +kernel
theorem c2198trr_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198trr.values = true := by
  decide +kernel
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 801414084035) c2198trl c2198trr (by decide +kernel) c2198trl_closed c2198trr_closed
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089802) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 15183117207
noncomputable def c2199tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300ccc033c003f003fc003c003f000000003000cc0003c00
noncomputable def c2199tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31003c73cc03f303fcc03c303f0c0fcc0030c0cc3003cc0
noncomputable def c2199tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62208) c2199tlll c2199tllr
noncomputable def c2199tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300d3c037f3f100037c00d3f3c7fcf13c3c7f0f10f3c4f3f1
noncomputable def c2199tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc37c30d0cc34f30d3f037fc0d03037cc0d0f034030d
noncomputable def c2199tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c2199tlrl c2199tlrr
noncomputable def c2199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c2199tll c2199tlr
noncomputable def c2199trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0eff038f00efc0383c0e0c0c83c323c337f0cd0f334300e
noncomputable def c2199trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330ccf033fc0cc0c33000ccc033fcc3bf0ceff33bc033
noncomputable def c2199trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c2199trll c2199trlr
noncomputable def c2199trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f3c0ffccf3000ffc03ff0cccf3333f0cffc3330ccfc0f3
noncomputable def c2199trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccffc33f0ccfcf33f3f0fffc3f030ffcc3f0f0fc033f
noncomputable def c2199trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c2199trrl c2199trrr
noncomputable def c2199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248883) c2199trl c2199trr
noncomputable def c2199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2199tl c2199tr
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 5 3 2 0x3f3c3f00), c2199t⟩
theorem c2199tlll_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tlll.values = true := by
  decide +kernel
theorem c2199tllr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tllr.values = true := by
  decide +kernel
theorem c2199tll_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62208) c2199tlll c2199tllr (by decide +kernel) c2199tlll_closed c2199tllr_closed
theorem c2199tlrl_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tlrl.values = true := by
  decide +kernel
theorem c2199tlrr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tlrr.values = true := by
  decide +kernel
theorem c2199tlr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c2199tlrl c2199tlrr (by decide +kernel) c2199tlrl_closed c2199tlrr_closed
theorem c2199tl_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c2199tll c2199tlr (by decide +kernel) c2199tll_closed c2199tlr_closed
theorem c2199trll_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199trll.values = true := by
  decide +kernel
theorem c2199trlr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199trlr.values = true := by
  decide +kernel
theorem c2199trl_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c2199trll c2199trlr (by decide +kernel) c2199trll_closed c2199trlr_closed
theorem c2199trrl_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199trrl.values = true := by
  decide +kernel
theorem c2199trrr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199trrr.values = true := by
  decide +kernel
theorem c2199trr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c2199trrl c2199trrr (by decide +kernel) c2199trrl_closed c2199trrr_closed
theorem c2199tr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248883) c2199trl c2199trr (by decide +kernel) c2199trl_closed c2199trr_closed
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2199tl c2199tr (by decide +kernel) c2199tl_closed c2199tr_closed
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 15205517207
noncomputable def c2200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303430d03c7fc000c400df303f003303c000000c003c00fc0
noncomputable def c2200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cffcf3f0cff33ffccc3e3cf8c323334fcd3cc8033
noncomputable def c2200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2200tl c2200tr
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2200t⟩
theorem c2200tl_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tl.values = true := by
  decide +kernel
theorem c2200tr_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tr.values = true := by
  decide +kernel
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2200tl c2200tr (by decide +kernel) c2200tl_closed c2200tr_closed
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 15208717207
noncomputable def c2201tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2e5ae72dd20b96b96b7482e5a272dd20b96adcb7482e5a012dd20b96896b7480000000040229d8000100001a001dd20b96ad6b748
noncomputable def c2201tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16ee739dc0006adce770016eb739dc0006b9ce770016ee5b9dc000689ce7702e5a0139dc005b896e770016eb5b9dc005b89ce770
noncomputable def c2201tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3511806863216) c2201tlll c2201tllr
noncomputable def c2201tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bb8d4b9889cb9252e62b72e494b98b9cb9252e6225ae494b98ad6b9250000ee1ca0400280079252e62012e494b98b96b925
noncomputable def c2201tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5c80ee8f1000ab73b974002b9cee5dcc52000b9b400039cee350172b5bb8d405cb96ee350172273b8d4b98804ee55
noncomputable def c2201tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24840171061) c2201tlrl c2201tlrr
noncomputable def c2201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c2201tll c2201tlr
noncomputable def c2201trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2e62e5b92e8b98804e4ba2e6225b92e8b98ad6e4ba000a7773278002b9dcc9e0172b73a3c405cb9ce8f1000a0001228b9880074ba
noncomputable def c2201trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb98805caa7000003c9a5c00039dc697cc52000367c0001ddc3832e62b7392e8b98b9ce4ba01520000e0c00039dc383
noncomputable def c2201trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796860933306) c2201trll c2201trlr
noncomputable def c2201trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcc52b5b96ef314b9cb5bbcc5201396ef314896e5bbcc52e5ad6ef31489cb5bbcc52012d6ef314896b5bbcc52b5ad6ef314adcb5bb
noncomputable def c2201trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b9dcbe70172e5c9b1c05c89dc6c7000ab772f9c05c89726c7cc5227396ef314adce5bbcc52e7396ec05cad726c7
noncomputable def c2201trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3510256461243) c2201trrl c2201trrr
noncomputable def c2201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3510196250043) c2201trl c2201trr
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24840562929) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0x73b87771ce72dce139ce5b96b7096e01dc0139ce5adcb1396e5ad6b5896b0096001c0010000), (unpackWindows 5 3 5 0xb92e6398a40028000), c2201t⟩
theorem c2201tlll_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tlll.values = true := by
  decide +kernel
theorem c2201tllr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tllr.values = true := by
  decide +kernel
theorem c2201tll_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3511806863216) c2201tlll c2201tllr (by decide +kernel) c2201tlll_closed c2201tllr_closed
theorem c2201tlrl_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tlrl.values = true := by
  decide +kernel
theorem c2201tlrr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tlrr.values = true := by
  decide +kernel
theorem c2201tlr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24840171061) c2201tlrl c2201tlrr (by decide +kernel) c2201tlrl_closed c2201tlrr_closed
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c2201tll c2201tlr (by decide +kernel) c2201tll_closed c2201tlr_closed
theorem c2201trll_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201trll.values = true := by
  decide +kernel
theorem c2201trlr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201trlr.values = true := by
  decide +kernel
theorem c2201trl_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796860933306) c2201trll c2201trlr (by decide +kernel) c2201trll_closed c2201trlr_closed
theorem c2201trrl_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201trrl.values = true := by
  decide +kernel
theorem c2201trrr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201trrr.values = true := by
  decide +kernel
theorem c2201trr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3510256461243) c2201trrl c2201trrr (by decide +kernel) c2201trrl_closed c2201trrr_closed
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3510196250043) c2201trl c2201trr (by decide +kernel) c2201trl_closed c2201trr_closed
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24840562929) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 15211917207
noncomputable def c2202tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31003c4fcc03cf00ffc00c300f0c00000033000fc003cc0
noncomputable def c2202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30323c0c8fccd3cf34ffcd0c334f0cd00c34330d0fc343ccd
noncomputable def c2202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c2202tll c2202tlr
noncomputable def c2202trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc33ff0ccf033fc0cc0c330c0f83c3e3f0c8f3323fcc80033
noncomputable def c2202trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0fcfffff3030fc033ffc3cffcf3fccccff33ffccff3f3
noncomputable def c2202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c2202trl c2202trr
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2202t⟩
theorem c2202tll_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tll.values = true := by
  decide +kernel
theorem c2202tlr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tlr.values = true := by
  decide +kernel
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c2202tll c2202tlr (by decide +kernel) c2202tll_closed c2202tlr_closed
theorem c2202trl_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202trl.values = true := by
  decide +kernel
theorem c2202trr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202trr.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c2202trl c2202trr (by decide +kernel) c2202trl_closed c2202trr_closed
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 15215117207
noncomputable def c2203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320c34ccd3f340310000cc03f000f1
noncomputable def c2203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffcf3ffcfc3330f8f3e00cff33
noncomputable def c2203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2203tl c2203tr
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2203t⟩
theorem c2203tl_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tl.values = true := by
  decide +kernel
theorem c2203tr_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tr.values = true := by
  decide +kernel
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2203tl c2203tr (by decide +kernel) c2203tl_closed c2203tr_closed
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 16453517207
noncomputable def c2204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc0e30cbc32f0ccccd33c7cf130c4000c000031f0c7ccd
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2204t⟩
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  decide +kernel
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 16485517207
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337cf13037c0d30c7c310003c0000c4cf1
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff0cc03f30cbc32f0f8c3f
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 17730317207
noncomputable def c2206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3ff3cbc330cfcc32f0c8ccd0000031f334cf2
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2206t⟩
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  decide +kernel
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 19013517207
noncomputable def c2207tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c31f0c70c00003000cc033c0
noncomputable def c2207tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbfcd30c83cd03c4ccdf334fcd
noncomputable def c2207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2207tll c2207tlr
noncomputable def c2207trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f0cc333fcccc0efccbcf2ffc8f0e
noncomputable def c2207trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33f3fcfff3f0fcf3f
noncomputable def c2207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2207trl c2207trr
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2207t⟩
theorem c2207tll_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tll.values = true := by
  decide +kernel
theorem c2207tlr_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tlr.values = true := by
  decide +kernel
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2207tll c2207tlr (by decide +kernel) c2207tll_closed c2207tlr_closed
theorem c2207trl_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207trl.values = true := by
  decide +kernel
theorem c2207trr_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207trr.values = true := by
  decide +kernel
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2207trl c2207trr (by decide +kernel) c2207trl_closed c2207trr_closed
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 19045517207
noncomputable def c2208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f34c323334f0d03343cd03c7fc000c7f000003c00f300c0d
noncomputable def c2208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfcff333cfcf3ffcc3333cccc3330f8f3ef0cff33
noncomputable def c2208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2208tl c2208tr
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2208t⟩
theorem c2208tl_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tl.values = true := by
  decide +kernel
theorem c2208tr_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tr.values = true := by
  decide +kernel
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2208tl c2208tr (by decide +kernel) c2208tl_closed c2208tr_closed
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 21570317327
noncomputable def c2209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc83313334fcd3330fcc00000c00c30031
noncomputable def c2209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcfff3cfff33fcbc33fccfc3f
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2209t⟩
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tl.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tr.values = true := by
  decide +kernel
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 21570317387
noncomputable def c2210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8ccd3f34c323f3003100000c03330331
noncomputable def c2210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcfff3cfff33fcbc33fccfc3f
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2210t⟩
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tl.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tr.values = true := by
  decide +kernel
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 21570317427
noncomputable def c2211tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c0303cc00003c00fc03fc0
noncomputable def c2211tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d0cc4c0df037ffc33f3cfc3ff0031
noncomputable def c2211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2211tll c2211tlr
noncomputable def c2211trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccccf23fcbc33ff34c323337ccd3f34f32
noncomputable def c2211trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3ffc3fffcc03f30fc33f
noncomputable def c2211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2211trl c2211trr
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2211t⟩
theorem c2211tll_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tll.values = true := by
  decide +kernel
theorem c2211tlr_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tlr.values = true := by
  decide +kernel
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2211tll c2211tlr (by decide +kernel) c2211tll_closed c2211tlr_closed
theorem c2211trl_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211trl.values = true := by
  decide +kernel
theorem c2211trr_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211trr.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2211trl c2211trr (by decide +kernel) c2211trl_closed c2211trr_closed
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 21570317447
noncomputable def c2212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdf334fcdfc37c0d3c34ccd0cc4ffc00c40fc00000c033f0c0d
noncomputable def c2212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cfcc3ff0fcf3fffcff33f3ccff23cc8cf2f0cc03f
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2212t⟩
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tl.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tr.values = true := by
  decide +kernel
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 21570317487
noncomputable def c2213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8ccd3f34c323ff003100000c033f0331
noncomputable def c2213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcfff3cfff33fcbc33fccfc3f
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2213t⟩
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tl.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tr.values = true := by
  decide +kernel
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 21570317527
noncomputable def c2214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd30c80310cc4ccd33f03fc00000c00f00ffc
noncomputable def c2214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f0cfff3ffccfcf333c8ff2f0cfff3
noncomputable def c2214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2214tl c2214tr
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2214t⟩
theorem c2214tl_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tl.values = true := by
  decide +kernel
theorem c2214tr_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tr.values = true := by
  decide +kernel
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2214tl c2214tr (by decide +kernel) c2214tl_closed c2214tr_closed
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 21570317587
noncomputable def c2215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc83313334fcd33f0ffc00000c00f00031
noncomputable def c2215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fffffc33ffcffcfff3cfff33fcbc33fccfc3f
noncomputable def c2215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2215tl c2215tr
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2215t⟩
theorem c2215tl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tl.values = true := by
  decide +kernel
theorem c2215tr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tr.values = true := by
  decide +kernel
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2215tl c2215tr (by decide +kernel) c2215tl_closed c2215tr_closed
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 22853517207
noncomputable def c2216tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c70c00003000cc033c0
noncomputable def c2216tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8fcdff34ccdfcc40f10337ccd
noncomputable def c2216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2216tll c2216tlr
noncomputable def c2216trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf0ef0cfff23ccbf32f3c8c0e
noncomputable def c2216trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33ff3cfff3f0fcf3f
noncomputable def c2216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2216trl c2216trr
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2216t⟩
theorem c2216tll_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tll.values = true := by
  decide +kernel
theorem c2216tlr_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tlr.values = true := by
  decide +kernel
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2216tll c2216tlr (by decide +kernel) c2216tll_closed c2216tlr_closed
theorem c2216trl_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216trl.values = true := by
  decide +kernel
theorem c2216trr_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216trr.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2216trl c2216trr (by decide +kernel) c2216trl_closed c2216trr_closed
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 22885517207
noncomputable def c2217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f13034f0df303fc00003c00fc00031
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcf3ffcc03f3cfbc3330c8f3230fbf33
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2217t⟩
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tl.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 24149517207
noncomputable def c2218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cffcf3f0cff33ffcc0f230c8f3233340000c000313f340ce
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2218t⟩
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  decide +kernel
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 3650333527
noncomputable def c2219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0fc0ff00c3cf3003c00000c0033033c0
noncomputable def c2219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7ffc00c70310ff33fcc3f0cfcf3f0ffc
noncomputable def c2219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2219tll c2219tlr
noncomputable def c2219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4f3dfcf70fdc0f433d3cc7f3100f733d
noncomputable def c2219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc33f03fccff3c8ff2cff4c3233cbff2
noncomputable def c2219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2219trl c2219trr
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2219t⟩
theorem c2219tll_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tll.values = true := by
  decide +kernel
theorem c2219tlr_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tlr.values = true := by
  decide +kernel
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2219tll c2219tlr (by decide +kernel) c2219tll_closed c2219tlr_closed
theorem c2219trl_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219trl.values = true := by
  decide +kernel
theorem c2219trr_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219trr.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2219trl c2219trr (by decide +kernel) c2219trl_closed c2219trr_closed
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 16450333527
noncomputable def c2220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c43313ff3ffc00c4cfcf3f03c00003c00f0f03fc
noncomputable def c2220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3fcbc33f0fcc32f0cbcfdf0f4cfdfff4cf2
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2220t⟩
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tl.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tr.values = true := by
  decide +kernel
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 1112733567
noncomputable def c2221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333f4c3233380310000cc0f0f033d
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2221t⟩
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  decide +kernel
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 1109549567
noncomputable def c2222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc33fccc0cef03bf0ef338c3233f4ffd3cf00000c00c3c00c4f32
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2222t⟩
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  decide +kernel
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 1141549327
noncomputable def c2223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfd3ff4fcc000030c3330031
noncomputable def c2223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfffef0fbf3ef3fbc33
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2223t⟩
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tl.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tr.values = true := by
  decide +kernel
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 8770357387
noncomputable def c2224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33003ccfd0000c0c00c4c32
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2224t⟩
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  decide +kernel
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 8770357587
noncomputable def c2225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33ff0f033fcf3f0cff33f03cc3233f4ffd3cf00000c00c3c00c4f32
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2225t⟩
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  decide +kernel
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 21570357387
noncomputable def c2226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8cfd3ff4c323f3003100000c03330331
noncomputable def c2226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcfff3cfff33fcbc33fccfc3f
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2226t⟩
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tl.values = true := by
  decide +kernel
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tr.values = true := by
  decide +kernel
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 21570357587
noncomputable def c2227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0cccf23fcbc3f33f40310cc4cfc00003c03ff0c32
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2227t⟩
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  decide +kernel
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 1090373227
noncomputable def c2228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfd30c83cc000000c0330031
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2228t⟩
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  decide +kernel
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 2370373247
noncomputable def c2229tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f31f3cc70031f0f30003103cc7c00c00f3303c00000003c0f0f0303cc
noncomputable def c2229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cfccfcbf3f23c0cf30fd0c0cb00fdffcc400fd0c3f433f2
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2229t⟩
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tl.values = true := by
  decide +kernel
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tr.values = true := by
  decide +kernel
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 15170373247
noncomputable def c2230tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff31ffcc40031f00c40f31fc03003cc0000003c0f0f03c3cc
noncomputable def c2230tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff3f23c0ccf0ff0c0cb3032c03f430fdcc3f433f2
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2230t⟩
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tl.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tr.values = true := by
  decide +kernel
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 1109573267
noncomputable def c2231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cc0ce0f3bf3330c8cfd3ff43cc000030000c4f32
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2231t⟩
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  decide +kernel
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 1128773267
noncomputable def c2232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313f33fcc00c43cc00000ccc3333cc
noncomputable def c2232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300f80fec3f8c3230f4cfdf3f7c32
noncomputable def c2232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2232tl c2232tr
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2232t⟩
theorem c2232tl_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tl.values = true := by
  decide +kernel
theorem c2232tr_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tr.values = true := by
  decide +kernel
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2232tl c2232tr (by decide +kernel) c2232tl_closed c2232tr_closed
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 1131973267
noncomputable def c2233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3303fb0fef0cbcfd30c8c3ec0c7fcc00c73cc00003cc3f30cfd
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2233t⟩
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  decide +kernel
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 3650373287
noncomputable def c2234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331ccc7fcc00c70310f333cc00000c0c300fcc
noncomputable def c2234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33fcf2f0cfc0ff3f4c32fcc403d33f4cf2
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2234t⟩
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tl.values = true := by
  decide +kernel
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tr.values = true := by
  decide +kernel
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 8770373287
noncomputable def c2235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cff3cfc33fccfff330c8cfd3ff43cc000030000c4f32
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2235t⟩
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  decide +kernel
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 16450373287
noncomputable def c2236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313f33fcc00c43cc00000ccc3333cc
noncomputable def c2236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0cc03f03fcc3230f4cfdf3f7c32
noncomputable def c2236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2236tl c2236tr
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2236t⟩
theorem c2236tl_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tl.values = true := by
  decide +kernel
theorem c2236tr_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tr.values = true := by
  decide +kernel
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2236tl c2236tr (by decide +kernel) c2236tl_closed c2236tr_closed
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 1090373327
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33ccbc33fccccfd3ff43cc000030000c4c32
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 3650373367
noncomputable def c2238tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x313ff000ccc00f30f3c000000f0c03f3000fc0
noncomputable def c2238tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33f7c0fd0c3f7cf3df00f7c33d0ccf43f3d
noncomputable def c2238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c2238tll c2238tlr
noncomputable def c2238trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc80f320cfc83032f0ff40ffdf3ff40332
noncomputable def c2238trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3c3ff30c3cc3cf30cfccf0cf
noncomputable def c2238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2238trl c2238trr
noncomputable def c2238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2238tl c2238tr
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2238t⟩
theorem c2238tll_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238tll.values = true := by
  decide +kernel
theorem c2238tlr_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238tlr.values = true := by
  decide +kernel
theorem c2238tl_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c2238tll c2238tlr (by decide +kernel) c2238tll_closed c2238tlr_closed
theorem c2238trl_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238trl.values = true := by
  decide +kernel
theorem c2238trr_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238trr.values = true := by
  decide +kernel
theorem c2238tr_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2238trl c2238trr (by decide +kernel) c2238trl_closed c2238trr_closed
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2238tl c2238tr (by decide +kernel) c2238tl_closed c2238tr_closed
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 10050373367
noncomputable def c2239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc320cc83fd3cf4cfd3ff40310cc40cc00003c00f30c3d
noncomputable def c2239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfffcfc0ffc3ccf3f3cfc3333c8ff2fcccff3
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2239t⟩
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tl.values = true := by
  decide +kernel
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tr.values = true := by
  decide +kernel
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 22850373367
noncomputable def c2240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233f43fd3ff403100003c00f30331
noncomputable def c2240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf333c8ff2f0ccff3
noncomputable def c2240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2240tl c2240tr
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2240t⟩
theorem c2240tl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tl.values = true := by
  decide +kernel
theorem c2240tr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tr.values = true := by
  decide +kernel
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2240tl c2240tr (by decide +kernel) c2240tl_closed c2240tr_closed
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 1109573387
noncomputable def c2241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfd3ff4031000000c0f300f1
noncomputable def c2241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333038f0e00cc333
noncomputable def c2241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2241tl c2241tr
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2241t⟩
theorem c2241tl_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tl.values = true := by
  decide +kernel
theorem c2241tr_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tr.values = true := by
  decide +kernel
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2241tl c2241tr (by decide +kernel) c2241tl_closed c2241tr_closed
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 1125573387
noncomputable def c2242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf43cc00c40f1f303fc00003c00fc000cc
noncomputable def c2242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc333fccfcf330f8f3e3ff4c323ccbc33
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2242t⟩
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tl.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tr.values = true := by
  decide +kernel
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 1135173387
noncomputable def c2243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf3f0ccc3e3cf833330c8cfd3ff403100003cc03c4f32
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2243t⟩
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  decide +kernel
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
