import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c2160M : Machine 4 := unpackMachine4 715947357
noncomputable def c2160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc3d33f7cfd03070c100c3c30f030c3d
noncomputable def c2160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cff320ccb3323ccbc0e
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2160t⟩
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tl.values = true := by
  decide +kernel
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tr.values = true := by
  decide +kernel
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 719147357
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f4c3df0f40fdf0300c100c0c30f0c30c1
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc0ec0cfc333ccbf32f0c8332ccc8c0e
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 725547357
noncomputable def c2162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfc0ef0cfc32f3f4c320ccbc3d00f4c3df030030f0c0c0c0304cfd
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2162t⟩
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  decide +kernel
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 728747357
noncomputable def c2163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc332f3f7c32f038c3df0f7c0c00c3c300304cfd
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2163t⟩
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  decide +kernel
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 731947357
noncomputable def c2164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40c100c3c30f030c3d
noncomputable def c2164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0ccc0ef0c8332003bc0e
noncomputable def c2164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2164tl c2164tr
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2164t⟩
theorem c2164tl_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tl.values = true := by
  decide +kernel
theorem c2164tr_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tr.values = true := by
  decide +kernel
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2164tl c2164tr (by decide +kernel) c2164tl_closed c2164tr_closed
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 741547357
noncomputable def c2165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc332f3f7c32f0f8c3df0f7c0c00c3c300304cfd
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2165t⟩
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  decide +kernel
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 744747357
noncomputable def c2166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f0fbc330ccbcfdf0c8c3ef0f40c130f7c0c00c3c30f004cfd
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2166t⟩
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  decide +kernel
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 747947357
noncomputable def c2167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc332f3f7c32f0f8c3df0f7c0c00c3c300304cfd
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2167t⟩
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  decide +kernel
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 751147357
noncomputable def c2168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc332f3f7c32f0f8c3df0f7c0c00c3c300304cfd
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2168t⟩
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  decide +kernel
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 760747357
noncomputable def c2169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc332f3f7c32f0f8c3df0f7c0c00c3c300304cfd
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2169t⟩
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  decide +kernel
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 4546355357
noncomputable def c2170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40c100c3c30f0330c1
noncomputable def c2170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3f3cff320ccb3323cc8c33
noncomputable def c2170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2170tl c2170tr
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2170t⟩
theorem c2170tl_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tl.values = true := by
  decide +kernel
theorem c2170tr_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tr.values = true := by
  decide +kernel
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2170tl c2170tr (by decide +kernel) c2170tl_closed c2170tr_closed
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 8386355357
noncomputable def c2171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0cccf30cc8cfdf3f4c3330f40c100f4c0c00c3c30f033c3d
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2171t⟩
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  decide +kernel
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 17346355357
noncomputable def c2172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f0fc332f3f7c32f0ccc3df0f7c0c00c3c300304cfd
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2172t⟩
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  decide +kernel
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 21186355357
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0304c3df0f4ccc00c3c30f033ccc
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3cc332fcf4cfdf3f7c33
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 706371357
noncomputable def c2174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccff33f0c0333cccf3c3ff000c3c30fcc3c0c
noncomputable def c2174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc33230ccf3333f4ffd0304c3d3cf4032
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2174t⟩
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tl.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tr.values = true := by
  decide +kernel
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 706379357
noncomputable def c2175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcc0fd30f4f3d0ccbfcc0307f0c00c3c0cf3303c1
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2175t⟩
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  decide +kernel
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 709587357
noncomputable def c2176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff30001f333f0c03303ccf033ff00033f3000c3c30f3c030c
noncomputable def c2176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc3303383ce3cccffd00c8f3d0304c3d33f4332
noncomputable def c2176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c2176tl c2176tr
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2176t⟩
theorem c2176tl_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tl.values = true := by
  decide +kernel
theorem c2176tr_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tr.values = true := by
  decide +kernel
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c2176tl c2176tr (by decide +kernel) c2176tl_closed c2176tr_closed
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 715987357
noncomputable def c2177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333cc0ce0cc800e0f38c3d33f7c0c00c3c300304032
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2177t⟩
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  decide +kernel
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 725587357
noncomputable def c2178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf330f4332033bf0c00c0330f0300c1
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2178t⟩
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  decide +kernel
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 728787357
noncomputable def c2179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3010307f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c2179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc3ce30ccf3300c83323cf4cfd3ff40ce
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2179t⟩
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tl.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tr.values = true := by
  decide +kernel
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 731987357
noncomputable def c2180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc80ce0304030f030c3d
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2180t⟩
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  decide +kernel
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 744787357
noncomputable def c2181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc80fe0304030f030c3d
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2181t⟩
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  decide +kernel
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 747987357
noncomputable def c2182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8cfdf3f7c320304c3d00c3c30f033c3d
noncomputable def c2182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33ffbffef0cfcfef0f80fe33f83fe
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2182t⟩
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tl.values = true := by
  decide +kernel
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tr.values = true := by
  decide +kernel
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 757587357
noncomputable def c2183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30cc8c3d3cf40fe0307cccff33c0c00c03f0fc303c1
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2183t⟩
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  decide +kernel
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 760787357
noncomputable def c2184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcc33230f4f3d03fbfcc0307f0c00c3c0cf3303c1
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2184t⟩
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184t.values = true := by
  decide +kernel
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 1986395357
noncomputable def c2185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff30001f333f0c03303ccf033ff00033f3000c3c30f3c030c
noncomputable def c2185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3ccf330ccf333fccffd00c8f3d0304c3d33f4332
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2185t⟩
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tl.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tr.values = true := by
  decide +kernel
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 8386395357
noncomputable def c2186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f433233cff0c00c0330f0300c1
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2186t⟩
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186t.values = true := by
  decide +kernel
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 9666395357
noncomputable def c2187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3010307f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c2187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cf3333ccff300c83323cf4cfd3ff4c33
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2187t⟩
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tl.values = true := by
  decide +kernel
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tr.values = true := by
  decide +kernel
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 10946395357
noncomputable def c2188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0cc8cf30304030f030c3d
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2188t⟩
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  decide +kernel
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 21186395357
noncomputable def c2189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc0ff0cc8c3d3cf4cf30307cccff33c0c00c03f0fc303c1
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2189t⟩
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189t.values = true := by
  decide +kernel
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 22466395357
noncomputable def c2190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff303fc33230f4f3d33cffcc0307f0c00c3c0cf3303c1
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2190t⟩
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190t.values = true := by
  decide +kernel
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 709443377
noncomputable def c2191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcccfc3c0cf3330f000c303003c03f0
noncomputable def c2191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c38f0e33cc33233043c13f04c0e
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2191t⟩
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tl.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tr.values = true := by
  decide +kernel
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 712667377
noncomputable def c2192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c323337ccd00cb0010307c0c00c3c3000070c1
noncomputable def c2192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc0e30cfc33fccb00e0ccb3323cc8c0e
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2192t⟩
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tl.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tr.values = true := by
  decide +kernel
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 712747377
noncomputable def c2193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3303bc320ccbc0ef3f40c133f7c0c00c3c30c004c32
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2193t⟩
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  decide +kernel
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 715851377
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ccdf337032f0300c100c3c30c0330c1
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3fcc8c0e0ccb3323ccbc0e
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 715859377
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d3337ccd00040c100c3c30f0330c1
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f038c3333cff320ccb3323cc8c0e
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 715867377
noncomputable def c2196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323337ccd00c80c100c3c30f0330c1
noncomputable def c2196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f038c3333cf00eccc8f32fcc8c0e
noncomputable def c2196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2196tl c2196tr
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2196t⟩
theorem c2196tl_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196tl.values = true := by
  decide +kernel
theorem c2196tr_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196tr.values = true := by
  decide +kernel
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2196tl c2196tr (by decide +kernel) c2196tl_closed c2196tr_closed
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 715899377
noncomputable def c2197tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x30fa8e739f0c3eb39ce7c0078f27c9d8c3ea000e7c30fa80739f001e201f27600788e7c9d800000000603cd4800018001e20001430078ce7c9d8
noncomputable def c2197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38f93e45000f3e4f91407f007cb35003039f2cf400c4e7cb3d00013e58804000727cb1dc3ea3e4e7c30facf939f00000000c804fe68003e25
noncomputable def c2197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3365897976304) c2197tll c2197tlr
noncomputable def c2197trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7f00006aa000e002bd1800072c43820001cb68e0800072dac1e00013e5b5840038f96d79061e39cf954187ce73e55061fc9cf9540000064382
noncomputable def c2197trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38f968eb000f3e5a3ac1878e7cadb061f39f2b6c187f27cadb000e3e5a24c003cf9689300313e59fa8fe68000483000e000e24c187807cadb
noncomputable def c2197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237570538) c2197trl c2197trr
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 105092955733) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x393e4e7c1cf801f27cb0f969f263e4f939ce731ce601cc0018000), (unpackWindows 6 3 5 0x7f0018061e7f340038000), c2197t⟩
theorem c2197tll_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tll.values = true := by
  decide +kernel
theorem c2197tlr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tlr.values = true := by
  decide +kernel
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3365897976304) c2197tll c2197tlr (by decide +kernel) c2197tll_closed c2197tlr_closed
theorem c2197trl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trl.values = true := by
  decide +kernel
theorem c2197trr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trr.values = true := by
  decide +kernel
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237570538) c2197trl c2197trr (by decide +kernel) c2197trl_closed c2197trr_closed
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 105092955733) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 715931377
noncomputable def c2198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f40c100c3c30f0330c1
noncomputable def c2198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccc0eccc8f32fccbc0e
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2198t⟩
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tl.values = true := by
  decide +kernel
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tr.values = true := by
  decide +kernel
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 715939377
noncomputable def c2199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc307c3d33f7c0100c3c30f0300c1
noncomputable def c2199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f038c3333cff320ccb3323cc8c0e
noncomputable def c2199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2199tl c2199tr
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2199t⟩
theorem c2199tl_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199tl.values = true := by
  decide +kernel
theorem c2199tr_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199tr.values = true := by
  decide +kernel
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2199tl c2199tr (by decide +kernel) c2199tl_closed c2199tr_closed
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 715947377
noncomputable def c2200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f40c100c3c30f0330c1
noncomputable def c2200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccc0eccc8f32fccbc0e
noncomputable def c2200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2200tl c2200tr
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2200t⟩
theorem c2200tl_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tl.values = true := by
  decide +kernel
theorem c2200tr_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tr.values = true := by
  decide +kernel
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2200tl c2200tr (by decide +kernel) c2200tl_closed c2200tr_closed
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 715987377
noncomputable def c2201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3200cb0320ccb0c133f7c0c00c3c300307cfd
noncomputable def c2201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33f3bfce30cf0ce0f3bc0e0038c0e033b3ce
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2201t⟩
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tl.values = true := by
  decide +kernel
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tr.values = true := by
  decide +kernel
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 719067377
noncomputable def c2202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203370cd0cc80c100c0c30f0330c1
noncomputable def c2202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03333cfc0efcc800e3038033
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2202t⟩
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tl.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tr.values = true := by
  decide +kernel
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 719147377
noncomputable def c2203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf03333ccc0e3ccbf32f03833203f70fd030403030c3c0cc307332
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2203t⟩
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  decide +kernel
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 719195377
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03bf32003b332c3f43323ccb0c1f3300c1f03003030c0c0c33300fd
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f3cf0f333cc3f3c0cff0e00cf30ef03830e3c380f3
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 725587377
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff3000cf033f0cfcc3cf000c3c300cc3ff0
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc3ce30ccf330cc8c0e33f4ffd00c8f0e
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 728667377
noncomputable def c2206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf33038c3300380320ccb00e0034c010307c0c00c3c300004ccd
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2206t⟩
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  decide +kernel
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 728715377
noncomputable def c2207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f0cf333fcc33c0ff000c0c303cc3c0c
noncomputable def c2207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff300cc33333ccc0e03343cd0cc8f0e
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2207t⟩
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tl.values = true := by
  decide +kernel
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tr.values = true := by
  decide +kernel
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 728747377
noncomputable def c2208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfc0ef0cc33230cbc323038cfd30f7c3d0304030f0c3c0c00f7cfd
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2208t⟩
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  decide +kernel
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 731987377
noncomputable def c2209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc133f7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c2209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc333ccccf33038f0e00c833200383ce
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2209t⟩
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tl.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tr.values = true := by
  decide +kernel
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 2015043377
noncomputable def c2210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3038cf30304030f030332
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2210t⟩
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  decide +kernel
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 8415043377
noncomputable def c2211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3038cf30304030f030332
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2211t⟩
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  decide +kernel
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 21215043377
noncomputable def c2212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc03f3c383323038cf30307cccff33c0c00c00f0fc303c1
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2212t⟩
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  decide +kernel
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 22495043377
noncomputable def c2213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f3038cf30304030f030332
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2213t⟩
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  decide +kernel
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 744643377
noncomputable def c2214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc8c3ef004030f0300c1
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2214t⟩
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  decide +kernel
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 747851377
noncomputable def c2215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330fbc320ccbc3ef3340c1333700c00c3c30f030c32
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2215t⟩
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  decide +kernel
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 747859377
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb00d3337ccd00040c100c3c30f0330c1
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3fcc8c3e0ccb3323ccbc3e
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 747867377
noncomputable def c2217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c80c100c3c30f0330c1
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0fbc3333cf03eccc8f32fcc8c3e
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2217t⟩
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tl.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 747891377
noncomputable def c2218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03200ccbf0cd00304f0cd3c0c8330c3cc30f00c000c3f030fc033f30c
noncomputable def c2218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc3cff0333f0fbfc3e0c3cff03e030f8303e3cccbf3323c0f83c3e
noncomputable def c2218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2218tl c2218tr
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2218t⟩
theorem c2218tl_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tl.values = true := by
  decide +kernel
theorem c2218tr_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tr.values = true := by
  decide +kernel
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2218tl c2218tr (by decide +kernel) c2218tl_closed c2218tr_closed
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 747899377
noncomputable def c2219tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x168da474f968003b25000169524740004a9220100011b48804000523691d01df68da32007780768c801df48da320077800050c000000006032d4800018001df69523200000003201
noncomputable def c2219tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe3b49e4c003c6d2793000e000de4c003800acbe3e5a000120c003ca9279300016910e08000006438200014910e08003c6d1b3d000f2a46cf40038ed1b3d000e3b4a99407c80006aa
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33420699957) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb46d48d803b5a548da43b4a54946d11da32a440018000), (unpackWindows 4 3 5 0x1f27cb40038000), c2219t⟩
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tl.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tr.values = true := by
  decide +kernel
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33420699957) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 747931377
noncomputable def c2220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30cc8c3ef0f8cfdf3f7c0c00c3c300307c32
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2220t⟩
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  decide +kernel
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 747939377
noncomputable def c2221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330fbc320ccbc3e33f40c1f0f7c0c00c3c30f007cfd
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2221t⟩
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  decide +kernel
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 747947377
noncomputable def c2222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30cc8c3ef0f8cfdf3f7c0c00c3c300307c32
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2222t⟩
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  decide +kernel
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 747987377
noncomputable def c2223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccbcfdf0c80c100c3c30f030cfd
noncomputable def c2223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfffef0cc3fef0f8cfef3f8ffe
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2223t⟩
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tl.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tr.values = true := by
  decide +kernel
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 751067377
noncomputable def c2224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33323337ccd0cc80c100c3c30f0330c1
noncomputable def c2224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3efccb03e30f8c33
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2224t⟩
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tl.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tr.values = true := by
  decide +kernel
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 751147377
noncomputable def c2225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cc33230fbc3e0304cfd00c3c30f033cfd
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2225t⟩
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  decide +kernel
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 757443377
noncomputable def c2226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc8c3e0330030f0300c1
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2226t⟩
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  decide +kernel
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 760715377
noncomputable def c2227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc33333ccc3e0f343323cf80c1f333fccf03003033c0ff0fc300cd
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2227t⟩
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  decide +kernel
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 760795377
noncomputable def c2228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30fcc33230f833e33300c100c3c0cfc300fd
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2228t⟩
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  decide +kernel
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 11003843377
noncomputable def c2229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf303cf0f03f8c3e0cf8cf30fc833203cbf0c00c3c0c030403e
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2229t⟩
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  decide +kernel
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 14843843377
noncomputable def c2230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f80fe33cc33200c3c0c03043f2
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2230t⟩
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  decide +kernel
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 17403843377
noncomputable def c2231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e3cf83320fc8c3ef333fcc00c3c0cfc300c1
noncomputable def c2231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccf33fcccff0ff8ffe03f8cfef3fbffe
noncomputable def c2231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2231tl c2231tr
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2231t⟩
theorem c2231tl_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tl.values = true := by
  decide +kernel
theorem c2231tr_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tr.values = true := by
  decide +kernel
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2231tl c2231tr (by decide +kernel) c2231tl_closed c2231tr_closed
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 21243843377
noncomputable def c2232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fc0fe30f8f3e33cc332ff300c1f330030f033f0c0f303f2
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2232t⟩
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  decide +kernel
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 23803843377
noncomputable def c2233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fc3fe3cf80fe33cc3f20304332f330030f033f0cff30c3e
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2233t⟩
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  decide +kernel
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 25083843377
noncomputable def c2234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8c3e030433203cbccc3f33f0c00c3c0c3333fcc
noncomputable def c2234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcf3f03fccff0fccff33cf80fe33ccc3f
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2234t⟩
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tl.values = true := by
  decide +kernel
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tr.values = true := by
  decide +kernel
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 4607043377
noncomputable def c2235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3e03cccf3030433200c0c0cf03003e
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2235t⟩
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  decide +kernel
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 8447043377
noncomputable def c2236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cc8c3e33cff0c00c0330f0300c1
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2236t⟩
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  decide +kernel
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 11007043377
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f8cf30304030f030332
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 14847043377
noncomputable def c2238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03cccf3030433200c0c0cf03003e
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2238t⟩
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  decide +kernel
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 17407043377
noncomputable def c2239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f8cf30304030f030332
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2239t⟩
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  decide +kernel
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 21247043377
noncomputable def c2240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc0ff3cf833230f8cf30307cccff33c0c00c03f0fc303c1
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2240t⟩
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  decide +kernel
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 22527043377
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff303fcf3e0cc8c3e33cffcc0307f0c00c3c0cf3303c1
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 23807043377
noncomputable def c2242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc83f23f33fcc0307f0c3333c0c00c0c0c3c33ccc
noncomputable def c2242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f33fcc0ff0ff80f330f833e3cf8cf3
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2242t⟩
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tl.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tr.values = true := by
  decide +kernel
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 25087043377
noncomputable def c2243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33cc3f30cf803e30f80f30307f0c3333c0c00c0c0c3c30332
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2243t⟩
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  decide +kernel
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 1989443397
noncomputable def c2244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcccfc3c0cf3330f000c303003c03f0
noncomputable def c2244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f33ccff3303c33233043c13f0430e
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2244t⟩
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tl.values = true := by
  decide +kernel
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tr.values = true := by
  decide +kernel
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 1992643397
noncomputable def c2245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0cc830e33cc0c100c3030f030cc1
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2245t⟩
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  decide +kernel
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 1995843397
noncomputable def c2246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20c38cf30304cc100c3030f030332
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2246t⟩
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  decide +kernel
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 1999043397
noncomputable def c2247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f0c380f333cc0c13304c0c00c3030f030332
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2247t⟩
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  decide +kernel
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 2005443397
noncomputable def c2248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3303ccc10cc830ef033f0c00c3030ccc00c1
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2248t⟩
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  decide +kernel
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 2024643397
noncomputable def c2249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0cc833e33cc0c100c3030f030cc1
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2249t⟩
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  decide +kernel
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 2027843397
noncomputable def c2250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33ccc0f3cfbcf20cfbf3e0cc8cc1f307c0c00c30300304cf2
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2250t⟩
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  decide +kernel
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 2031043397
noncomputable def c2251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0cc833e33cc0c100c3030f030cc1
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2251t⟩
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  decide +kernel
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 2037443397
noncomputable def c2252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33ccc03c30f000c3030ccc33f0
noncomputable def c2252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f33ccff3303c33233043c13f0433e
noncomputable def c2252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2252tl c2252tr
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2252t⟩
theorem c2252tl_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tl.values = true := by
  decide +kernel
theorem c2252tr_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tr.values = true := by
  decide +kernel
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2252tl c2252tr (by decide +kernel) c2252tl_closed c2252tr_closed
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 2040643397
noncomputable def c2253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3303ccc10cc833ef033f0c00c3030ccc00c1
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2253t⟩
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  decide +kernel
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 2043843397
noncomputable def c2254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf033f0cf3330f000c3030ccc33f0
noncomputable def c2254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f33ccff3303c0f23304fc10cc833e
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2254t⟩
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tl.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tr.values = true := by
  decide +kernel
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 2047043397
noncomputable def c2255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303ccf3003c33e330433203cff0cf030f0cccc0030c0c033030300c1
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2255t⟩
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  decide +kernel
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 3266291397
noncomputable def c2256tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3c33cf0ffc3c0c0cc0f3000c0c30f0c3f30
noncomputable def c2256tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340c1c3073c1c004301f333fcc0007301
noncomputable def c2256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2256tll c2256tlr
noncomputable def c2256trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0ccf32fcc803330cbc323f37fcd00c8332
noncomputable def c2256trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3cc0ff03cf0f3fcfff3fccccf3f3cc00f
noncomputable def c2256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2256trl c2256trr
noncomputable def c2256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2256tl c2256tr
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2256t⟩
theorem c2256tll_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tll.values = true := by
  decide +kernel
theorem c2256tlr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tlr.values = true := by
  decide +kernel
theorem c2256tl_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2256tll c2256tlr (by decide +kernel) c2256tll_closed c2256tlr_closed
theorem c2256trl_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256trl.values = true := by
  decide +kernel
theorem c2256trr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256trr.values = true := by
  decide +kernel
theorem c2256tr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2256trl c2256trr (by decide +kernel) c2256trl_closed c2256trr_closed
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2256tl c2256tr (by decide +kernel) c2256tl_closed c2256tr_closed
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 3266299397
noncomputable def c2257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c2257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0dcf0400dcc040c1c304c0d
noncomputable def c2257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c2257tll c2257tlr
noncomputable def c2257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3323ccbf3200c8c32f334fcdff37c32
noncomputable def c2257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3cc0ff03cf0ff3ccff33ccff3333cfff3
noncomputable def c2257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2257trl c2257trr
noncomputable def c2257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2257tl c2257tr
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2257t⟩
theorem c2257tll_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tll.values = true := by
  decide +kernel
theorem c2257tlr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tlr.values = true := by
  decide +kernel
theorem c2257tl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c2257tll c2257tlr (by decide +kernel) c2257tll_closed c2257tlr_closed
theorem c2257trl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257trl.values = true := by
  decide +kernel
theorem c2257trr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257trr.values = true := by
  decide +kernel
theorem c2257tr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2257trl c2257trr (by decide +kernel) c2257trl_closed c2257trr_closed
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2257tl c2257tr (by decide +kernel) c2257tl_closed c2257tr_closed
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 3266371397
noncomputable def c2258tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf3303f000c3c3033c0ff0
noncomputable def c2258tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f73c133f70c1ff3300103043c1
noncomputable def c2258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2258tll c2258tlr
noncomputable def c2258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cc0f3fcfff3f03ccf3f0cc3333cc8c32f0c8332fccbcf3
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2258t⟩
theorem c2258tll_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tll.values = true := by
  decide +kernel
theorem c2258tlr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tlr.values = true := by
  decide +kernel
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2258tll c2258tlr (by decide +kernel) c2258tll_closed c2258tlr_closed
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tr.values = true := by
  decide +kernel
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 3266379397
noncomputable def c2259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff4ffd33f43c1cf07cfd0307fccc007c0c00c3c30f3330c1
noncomputable def c2259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f303cff3ffcfc0f33cff32f0cc33230cbc323ccbcf3
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2259t⟩
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tl.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tr.values = true := by
  decide +kernel
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 4546251397
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c304ccdf337c0c00c3c30c0300c1
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cfcf3303cc33ccc8f32fccbc33
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 4546259397
noncomputable def c2261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d3337ccd00040c100c3c30f0330c1
noncomputable def c2261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cfcf3303ff320ccb3323cc8c33
noncomputable def c2261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2261tl c2261tr
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2261t⟩
theorem c2261tl_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tl.values = true := by
  decide +kernel
theorem c2261tr_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tr.values = true := by
  decide +kernel
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2261tl c2261tr (by decide +kernel) c2261tl_closed c2261tr_closed
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 4546275397
noncomputable def c2262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323337ccd00c80c100c3c30f0330c1
noncomputable def c2262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3cf00f303cc33ccc8f32fcc8cf3
noncomputable def c2262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2262tl c2262tr
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2262t⟩
theorem c2262tl_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tl.values = true := by
  decide +kernel
theorem c2262tr_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tr.values = true := by
  decide +kernel
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2262tl c2262tr (by decide +kernel) c2262tl_closed c2262tr_closed
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 4546291397
noncomputable def c2263tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccdcc3340ccd03304f30c0030430cd00c30f3303c0300330000c0f0300ccc0c30c
noncomputable def c2263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c0fcc03c3c0fcf3cf30f30f3cc300fcf0cc0c330f0ccc332300c80332cc0cc30f3
noncomputable def c2263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c2263tl c2263tr
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2263t⟩
theorem c2263tl_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263tl.values = true := by
  decide +kernel
theorem c2263tr_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263tr.values = true := by
  decide +kernel
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c2263tl c2263tr (by decide +kernel) c2263tl_closed c2263tr_closed
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 4546315397
noncomputable def c2264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccbccdc0c833203070c100c3c30f030ccd
noncomputable def c2264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc0f0c3f30f33cfcf303cb0f230ccc0f
noncomputable def c2264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2264tl c2264tr
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2264t⟩
theorem c2264tl_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tl.values = true := by
  decide +kernel
theorem c2264tr_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tr.values = true := by
  decide +kernel
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2264tl c2264tr (by decide +kernel) c2264tl_closed c2264tr_closed
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 4546331397
noncomputable def c2265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f40c100c3c30f0330c1
noncomputable def c2265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf3303cc33ccc8f32fcc8cf3
noncomputable def c2265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2265tl c2265tr
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2265t⟩
theorem c2265tl_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tl.values = true := by
  decide +kernel
theorem c2265tr_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tr.values = true := by
  decide +kernel
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2265tl c2265tr (by decide +kernel) c2265tl_closed c2265tr_closed
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 4546355397
noncomputable def c2266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f40c100c3c30f0330c1
noncomputable def c2266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf3303cc33ccc8f32fcc8cf3
noncomputable def c2266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2266tl c2266tr
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2266t⟩
theorem c2266tl_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tl.values = true := by
  decide +kernel
theorem c2266tr_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tr.values = true := by
  decide +kernel
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2266tl c2266tr (by decide +kernel) c2266tl_closed c2266tr_closed
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 5826291397
noncomputable def c2267tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0c00304f00cccfc33ff03cc303f30cc3c00330000c330300ccc33cf0
noncomputable def c2267tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0f33ccc30f30f3cc0332300ccc3cd303340ccd33f34c333
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2267t⟩
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tl.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tr.values = true := by
  decide +kernel
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 5826307397
noncomputable def c2268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcf3303f0333ccbf3233cc33203370cd030403030c3c0cc307332
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2268t⟩
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  decide +kernel
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 5826371397
noncomputable def c2269tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1e8b00e77744dd28b0000040c000ed0000040c000ed1cef140c000001cef1180000000000018001e8b00000180a528b00000180a528b0000040c
noncomputable def c2269tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3ee9400073bd03d29400073bd0a529400073bd0dd29400073bd00000700073bd03ee8b0000374ca6e8b0000374cdee8b0000374c01e9400073bd0
noncomputable def c2269tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2905506721052492) c2269tllll c2269tlllr
noncomputable def c2269tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xdef6d0007345cdd36d0007345c3ef6d0007345ca6f6d0007345c3d36d0007345cdee9400073bd03d28b0007345c01f6d0007345ca536d0007345c
noncomputable def c2269tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1e9400e77c51dd294000039ad000f400e77c513d294000039ad000009de232010000000e7789d000f4000039ada5294000039ad
noncomputable def c2269tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12801) c2269tllrl c2269tllrr
noncomputable def c2269tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2936331701795792) c2269tlll c2269tllr
noncomputable def c2269tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xdd37400e77c5101f7400e77c513d37400e77c51a537400e77c51a6e9400e77c51a529400e77c51dd29400e77c513ee9400e77c51dee9400e77c51
noncomputable def c2269tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3d2941cef8dd2000f41cef8dd201e941cef8dd200000bc464382a6f7400e77c51def7400e77c510000000064382000071cef8dd2
noncomputable def c2269tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1107706440547409) c2269tlrll c2269tlrlr
noncomputable def c2269tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3ef741cef8dd23d3741cef8dd2a53741cef8dd2dd3741cef8dd2dee941cef8dd2dd2941cef8dd23ee941cef8dd2a6e941cef8dd201f741cef8dd2
noncomputable def c2269tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xa6e9b1cef8dd2dd29b1cef8dd23ee9b1cef8dd23d29b1cef8dd2def741cef8dd2000fb1cef8dd201e9b1cef8dd2a529b1cef8dd2
noncomputable def c2269tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2937294259457490) c2269tlrrl c2269tlrrr
noncomputable def c2269tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2905545861205458) c2269tlrl c2269tlrr
noncomputable def c2269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1075958042295377) c2269tll c2269tlr
noncomputable def c2269trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x79de23693a6f7b1cef8dd2def7b1cef8dd20000700003693dd37b1cef8dd201f7b1cef8dd23d37b1cef8dd2a537b1cef8dd23ef7b1cef8dd2
noncomputable def c2269trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3ef74000735a33d374000735a3a5374000735a3dd374000735a33d294000735a3a5294000005a3dd294000005a3000f41cef15a301f74000735a3
noncomputable def c2269trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1047972021667) c2269trlll c2269trllr
noncomputable def c2269trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3d2940006ea2fa6e9400008a2fdee9400008a2f01e9400e68a2fdd29400008a2fdef74000735a33d29400008a2fa529400008a2f3ee9400008a2f
noncomputable def c2269trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xdef740006ea2f3ef740006ea2fa6f740006ea2fa53740006ea2fdd2940006ea2f01f740006ea2f3d3740006ea2fdd3740006ea2f
noncomputable def c2269trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2905545376197167) c2269trlrl c2269trlrr
noncomputable def c2269trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2937293774468515) c2269trll c2269trlr
noncomputable def c2269trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xa6e9b00e68a37a529b00e68a37dd29b00e68a373ee9b00e68a3701e9b00e68a370000700008a37000079de28a37000fb00e68a373d29b00e68a37
noncomputable def c2269trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xa5294000035bba6f7b00e68a37def7b00e68a37dd37b00e68a3701f7b00e68a373d37b00e68a37a537b00e68a373ef7b00e68a37
noncomputable def c2269trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3921524199688759) c2269trrll c2269trrlr
noncomputable def c2269trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3ee9b00e776e33d29b00e776e3a529b00e776e3dd29b00e776e3000fb00e776e3a6e94000035bbdee94000035bb01e9400e775bb01e9b00e776e3
noncomputable def c2269trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xdef7b00e776e33ef7b00e776e3a6f7b00e776e3a537b00e776e3dee9b00e776e301f7b00e776e33d37b00e776e3dd37b00e776e3
noncomputable def c2269trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2936361781262051) c2269trrrl c2269trrrr
noncomputable def c2269trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1106744352716219) c2269trrl c2269trrr
noncomputable def c2269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1048457439791) c2269trl c2269trr
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3921524670041554) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 5 0xe77000731cef19de230000300000), (unpackWindows 32 4 5 0xdef7ba6f7b3ef7bdd37ba537b3d37b01f7bdee9ba6e9b3ee9bdd29ba529b3d29b01e9b000fbdef74a6f743ef74dd374a53743d37401f74dee94a6e943ee94dd294a52943d29401e94000f40000700000), c2269t⟩
theorem c2269tllll_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269tllll.values = true := by
  decide +kernel
theorem c2269tlllr_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269tlllr.values = true := by
  decide +kernel
theorem c2269tlll_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2905506721052492) c2269tllll c2269tlllr (by decide +kernel) c2269tllll_closed c2269tlllr_closed
theorem c2269tllrl_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269tllrl.values = true := by
  decide +kernel
theorem c2269tllrr_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269tllrr.values = true := by
  decide +kernel
theorem c2269tllr_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12801) c2269tllrl c2269tllrr (by decide +kernel) c2269tllrl_closed c2269tllrr_closed
theorem c2269tll_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2936331701795792) c2269tlll c2269tllr (by decide +kernel) c2269tlll_closed c2269tllr_closed
theorem c2269tlrll_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269tlrll.values = true := by
  decide +kernel
theorem c2269tlrlr_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269tlrlr.values = true := by
  decide +kernel
theorem c2269tlrl_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1107706440547409) c2269tlrll c2269tlrlr (by decide +kernel) c2269tlrll_closed c2269tlrlr_closed
theorem c2269tlrrl_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269tlrrl.values = true := by
  decide +kernel
theorem c2269tlrrr_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269tlrrr.values = true := by
  decide +kernel
theorem c2269tlrr_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2937294259457490) c2269tlrrl c2269tlrrr (by decide +kernel) c2269tlrrl_closed c2269tlrrr_closed
theorem c2269tlr_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2905545861205458) c2269tlrl c2269tlrr (by decide +kernel) c2269tlrl_closed c2269tlrr_closed
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1075958042295377) c2269tll c2269tlr (by decide +kernel) c2269tll_closed c2269tlr_closed
theorem c2269trlll_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269trlll.values = true := by
  decide +kernel
theorem c2269trllr_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269trllr.values = true := by
  decide +kernel
theorem c2269trll_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1047972021667) c2269trlll c2269trllr (by decide +kernel) c2269trlll_closed c2269trllr_closed
theorem c2269trlrl_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269trlrl.values = true := by
  decide +kernel
theorem c2269trlrr_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269trlrr.values = true := by
  decide +kernel
theorem c2269trlr_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2905545376197167) c2269trlrl c2269trlrr (by decide +kernel) c2269trlrl_closed c2269trlrr_closed
theorem c2269trl_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2937293774468515) c2269trll c2269trlr (by decide +kernel) c2269trll_closed c2269trlr_closed
theorem c2269trrll_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269trrll.values = true := by
  decide +kernel
theorem c2269trrlr_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269trrlr.values = true := by
  decide +kernel
theorem c2269trrl_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3921524199688759) c2269trrll c2269trrlr (by decide +kernel) c2269trrll_closed c2269trrlr_closed
theorem c2269trrrl_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269trrrl.values = true := by
  decide +kernel
theorem c2269trrrr_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269trrrr.values = true := by
  decide +kernel
theorem c2269trrr_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2936361781262051) c2269trrrl c2269trrrr (by decide +kernel) c2269trrrl_closed c2269trrrr_closed
theorem c2269trr_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1106744352716219) c2269trrl c2269trrr (by decide +kernel) c2269trrl_closed c2269trrr_closed
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1048457439791) c2269trl c2269trr (by decide +kernel) c2269trl_closed c2269trr_closed
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 3) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3921524670041554) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 5826387397
noncomputable def c2270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc83f20ccb3323ccb0c103f7c0c00c0c3003070fd
noncomputable def c2270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f303fc0fc0cccf33fcbff200cfcf3
noncomputable def c2270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2270tl c2270tr
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2270t⟩
theorem c2270tl_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tl.values = true := by
  decide +kernel
theorem c2270tr_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tr.values = true := by
  decide +kernel
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2270tl c2270tr (by decide +kernel) c2270tl_closed c2270tr_closed
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 8386251397
noncomputable def c2271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c33200cccf3f0300c100c0c3000300cd
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2271t⟩
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  decide +kernel
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 8386259397
noncomputable def c2272tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xd300340001c000400c100030c00c000c030303c0c0f00c
noncomputable def c2272tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fcc03c3033cc0cc30f3300c803320c33730cd000c80033
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2272t⟩
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272tl.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272tr.values = true := by
  decide +kernel
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 8386275397
noncomputable def c2273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c33200cccf3f0300c100c0c3000300cd
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2273t⟩
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  decide +kernel
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 8386291397
noncomputable def c2274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3303c33203040cd00cc00cf03033000c0c303cc3f0c
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2274t⟩
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  decide +kernel
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 8386299397
noncomputable def c2275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x4301f333c0cfc33fccffc3f30f3c3c3000c0c303cc000c
noncomputable def c2275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3ccf330ccf333fcc0320cc8ccd0c340cd3f34033
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2275t⟩
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tl.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tr.values = true := by
  decide +kernel
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 8386307397
noncomputable def c2276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c33200cccf3f0300c100c0c3000300cd
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2276t⟩
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  decide +kernel
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 8386315397
noncomputable def c2277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33ccc33c0ff000c0c303cc000c
noncomputable def c2277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f33ccff3303c03303343cd0cc8333
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2277t⟩
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tl.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tr.values = true := by
  decide +kernel
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
