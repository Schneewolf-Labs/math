import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c2388M : Machine 4 := unpackMachine4 14979095257
noncomputable def c2388tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cfcc3c0c0c3033000c0c30f0c0f30
noncomputable def c2388tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c733103c7fcc3333ccc3f33031
noncomputable def c2388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2388tll c2388tlr
noncomputable def c2388trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23337ccdcf340cdcfc700dcc370cd
noncomputable def c2388trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3f30fc8ff2ffc8cff
noncomputable def c2388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2388trl c2388trr
noncomputable def c2388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2388tl c2388tr
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2388t⟩
theorem c2388tll_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tll.values = true := by
  decide +kernel
theorem c2388tlr_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tlr.values = true := by
  decide +kernel
theorem c2388tl_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2388tll c2388tlr (by decide +kernel) c2388tll_closed c2388tlr_closed
theorem c2388trl_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388trl.values = true := by
  decide +kernel
theorem c2388trr_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388trr.values = true := by
  decide +kernel
theorem c2388tr_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2388trl c2388trr (by decide +kernel) c2388trl_closed c2388trr_closed
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2388tl c2388tr (by decide +kernel) c2388tl_closed c2388tr_closed
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 14979111257
noncomputable def c2389tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330f0c00c0c0cf033f0c
noncomputable def c2389tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33700dcc370f1c0c733103c73f1
noncomputable def c2389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2389tll c2389tlr
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcc0fff3fcff2f3c83f2fcc8c32f0c8f3233cbff2
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2389t⟩
theorem c2389tll_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tll.values = true := by
  decide +kernel
theorem c2389tlr_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tlr.values = true := by
  decide +kernel
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2389tll c2389tlr (by decide +kernel) c2389tll_closed c2389tlr_closed
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 14979151257
noncomputable def c2390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c800f1300f7c03dcc330f0cc000c3300c0c330c031
noncomputable def c2390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff00ffcc3fff0ffcc0ffcc3c803f203fcfc0ff
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c2390t⟩
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tl.values = true := by
  decide +kernel
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tr.values = true := by
  decide +kernel
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 14979175257
noncomputable def c2391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1c0c40f13f33ccc0f33fccf030ff0ffc3cf000c0cf00fc0ccc
noncomputable def c2391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fc3f20fcc3ff33c8ffdfff43fd03f70fdcff7cf2
noncomputable def c2391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2391tl c2391tr
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2391t⟩
theorem c2391tl_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tl.values = true := by
  decide +kernel
theorem c2391tr_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tr.values = true := by
  decide +kernel
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2391tl c2391tr (by decide +kernel) c2391tl_closed c2391tr_closed
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 14979191257
noncomputable def c2392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f703103c703df330fcc00c3c0c3333fcc
noncomputable def c2392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcfff3fcbff233cbcf20fc83f3
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2392t⟩
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tl.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tr.values = true := by
  decide +kernel
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 14991847277
noncomputable def c2393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00cf03f2f0fcbc00e003c700f1000c0f0ccfc33003f2
noncomputable def c2393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffffff30cfff33ffc3fcfcff33c0cff03303fccfff3
noncomputable def c2393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c2393tl c2393tr
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2393t⟩
theorem c2393tl_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tl.values = true := by
  decide +kernel
theorem c2393tr_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tr.values = true := by
  decide +kernel
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c2393tl c2393tr (by decide +kernel) c2393tl_closed c2393tr_closed
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 15007847277
noncomputable def c2394t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3c0cff03303fcc03f2000c0f0cc003c7c00e
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2394t⟩
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394t.values = true := by
  decide +kernel
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 15023847277
noncomputable def c2395t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffcf033fc0cc0ff300fcbc03e000c0f0cc003c73033
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2395t⟩
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395t.values = true := by
  decide +kernel
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 15036647277
noncomputable def c2396t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfffc03e03fccf0f2000c0f0cc003c403f2
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2396t⟩
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 2) c2396t.values = true := by
  decide +kernel
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 14979095297
noncomputable def c2397tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x62a01cf4d718a8073d350000000ca0718c0e7ac54c55a000e7a13780003d35003039eb15000069fac24026e01e9f03156800050c00000000602f068000180026e000e05018c0e7ac54
noncomputable def c2397tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18c0073aebc63001cebaf18a80036cf00120196e7c18a807a6bf00303d3ebaead500004830000329d20d494800048300000194e0929480004836a92000120d378000068f
noncomputable def c2397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1224015197) c2397tl c2397tr
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3d00731e9e01940018000), (unpackWindows 14 3 5 0x318c0318003004df18a83154de18ab6ad53549525294a40048000), c2397t⟩
theorem c2397tl_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397tl.values = true := by
  decide +kernel
theorem c2397tr_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397tr.values = true := by
  decide +kernel
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1224015197) c2397tl c2397tr (by decide +kernel) c2397tl_closed c2397tr_closed
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 14979175297
noncomputable def c2398tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x123cbf35409a80797c00000000ca053580003cb5026a000e05000065f9b2400000000602b0680001809aa60001430169807953c
noncomputable def c2398tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb0f2f9e74d600001a3c0048065a9fb4d4000e79d53500004834a52000120d49480004839a92000120c0000ca7483
noncomputable def c2398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c2398tl c2398tr
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x791e5e01940018000), (unpackWindows 12 3 5 0x2c04d4169cd534d6169a95354d49525294a40048000), c2398t⟩
theorem c2398tl_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398tl.values = true := by
  decide +kernel
theorem c2398tr_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398tr.values = true := by
  decide +kernel
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c2398tl c2398tr (by decide +kernel) c2398tl_closed c2398tr_closed
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 14979191297
noncomputable def c2399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f203f40f1c3c70fd3f30cccf330c0c00c0c30f033fcc
noncomputable def c2399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffffcf3f33fcfc33c0ccc330fcf03f
noncomputable def c2399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2399tl c2399tr
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2399t⟩
theorem c2399tl_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tl.values = true := by
  decide +kernel
theorem c2399tr_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tr.values = true := by
  decide +kernel
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2399tl c2399tr (by decide +kernel) c2399tl_closed c2399tr_closed
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 14979047337
noncomputable def c2400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f2ff300f10fccf0cfc30c0c00c000cf033ccc
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2400t⟩
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  decide +kernel
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 14979095357
noncomputable def c2401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff03c8c0d3c343f200c7cccff33c0c00c000cfc300f1
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2401t⟩
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  decide +kernel
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 14979103357
noncomputable def c2402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff03c8c0d3c343f203c7fcc00c7f0c00c3c0cf33000d
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2402t⟩
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  decide +kernel
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 14979151357
noncomputable def c2403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbcf20fc83f33cf40f130f7ccc00c3c0cff33c32
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2403t⟩
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  decide +kernel
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 14979175357
noncomputable def c2404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff03c8c3d3cf43f20cc7cccff33f0c00c3c0c03300f1
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2404t⟩
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  decide +kernel
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 14979183357
noncomputable def c2405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fc8f3d03f43f30fc7fcc03c7f0c00c3c0cf330c3d
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2405t⟩
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405t.values = true := by
  decide +kernel
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 14985447377
noncomputable def c2406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc703103c70f1f330fcc00c3c0c3333fcc
noncomputable def c2406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff303830e33c83f23fc8f0e
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2406t⟩
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tl.values = true := by
  decide +kernel
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tr.values = true := by
  decide +kernel
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 15020647377
noncomputable def c2407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfbff230f83f3f3c80f1f0cbccc00c3c0cff303f2
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2407t⟩
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407t.values = true := by
  decide +kernel
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 15036647377
noncomputable def c2408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc0fe30f8f3e0fcffcc03c7f0c00c3c0cf3303f2
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2408t⟩
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408t.values = true := by
  decide +kernel
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 14979095397
noncomputable def c2409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c2409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0334ccdf337fcc3c33f0cf3300f1
noncomputable def c2409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2409tll c2409tlr
noncomputable def c2409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fccfcf30fcfc330fc803330ccf33
noncomputable def c2409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c2409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c2409trl c2409trr
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2409t⟩
theorem c2409tll_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tll.values = true := by
  decide +kernel
theorem c2409tlr_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tlr.values = true := by
  decide +kernel
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2409tll c2409tlr (by decide +kernel) c2409tll_closed c2409tlr_closed
theorem c2409trl_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409trl.values = true := by
  decide +kernel
theorem c2409trr_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409trr.values = true := by
  decide +kernel
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c2409trl c2409trr (by decide +kernel) c2409trl_closed c2409trr_closed
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 14979103397
noncomputable def c2410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c2410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff03c83f20c34ccd3f343f3
noncomputable def c2410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2410tl c2410tr
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2410t⟩
theorem c2410tl_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410tl.values = true := by
  decide +kernel
theorem c2410tr_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410tr.values = true := by
  decide +kernel
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2410tl c2410tr (by decide +kernel) c2410tl_closed c2410tr_closed
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 14979175397
noncomputable def c2411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f43f133f7fcc0f30fcc03c7c0c3fc3ff0f3c0030f0c0cf00fc3ccc
noncomputable def c2411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33fcc3f0fccff30cccffdfff43f233cfc3f
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2411t⟩
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tl.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tr.values = true := by
  decide +kernel
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 14979183397
noncomputable def c2412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f333fcc03c7ff000c3c30f3c3c0c
noncomputable def c2412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fc3f30ff4ffd0fc8c3f
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2412t⟩
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tl.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tr.values = true := by
  decide +kernel
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 14979095437
noncomputable def c2413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf3f3cffc3c3c0cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c2413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffffcd0fc83f3f3343cdfff00f13334fcd
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2413t⟩
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tl.values = true := by
  decide +kernel
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tr.values = true := by
  decide +kernel
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 14979103437
noncomputable def c2414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd3034031f3f3ffc03c7ff0f0f3f3000c3c30f3c3f3c
noncomputable def c2414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff03c83f20fcfccd3f37f0d0c34f0d3337fcd
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2414t⟩
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tl.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tr.values = true := by
  decide +kernel
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 14979175437
noncomputable def c2415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfff3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2415t⟩
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  decide +kernel
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 14979183437
noncomputable def c2416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3f333ffffd0ff4ffd0fc8cfd03c43f1f3f0030f0c3c3cfff3cfd
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2416t⟩
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416t.values = true := by
  decide +kernel
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 14979063457
noncomputable def c2417t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc0ff3fc3c803f20cffc00f1fc037f0fc000c0f0fcf00c4f0f2
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2417t⟩
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417t.values = true := by
  decide +kernel
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 14979079457
noncomputable def c2418t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cfff30333c0cff033fc03403f2000c0f0fc003c7c033
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2418t⟩
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418t.values = true := by
  decide +kernel
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 14979119457
noncomputable def c2419tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x13b002b5af0026ff00015af00001b002b5af0026efad6b55d4026ef002b55d4026ef056b55d40013f00015af04ddf1ad6b5ab04ddf1002b5ab04ddf1056b5ab00273100000ab0000000000018000139000039944ddf100000ab04ddf100015ab0026ef000155d4
noncomputable def c2419tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x4ddeb00015655026efad6b5e454ddeb00000655026ef002b5e45026ef00015e450013900015e45026ef056b5e4500000000032810013bad6b5af0026ffad6b5af0026ff056b5af00001b056b5af00013b056b5af00001bad6b5af0027330000060d
noncomputable def c2419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 42876661357296) c2419tll c2419tlr
noncomputable def c2419trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xad6bcda70000900065c9f00000056bcda70000000ca748300137ad6b5e7d000000006538200000ad6bc48300137002b5e7d00009ad6b5e6d00009002b5e7d00009056b5e6d4ddeb056b56554ddebad6b565500000056b5e6d00000ad6b5e6d00137056b5e7d
noncomputable def c2419trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x9ad6b5bf300009002bcfe700009056b5bf300009056bcddf00137056b57d700137ad6b57d700009ad6bcddf001390000c8cf00137056bcfbf00137ad6bcfbf026efad6ac8af026ef002ac8af026ef056ac8af00137002bcfbf00137002b57d7
noncomputable def c2419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 42807939090607) c2419trl c2419trr
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1369901296735829) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0xad6b5056b5002b500015000650000300000), (unpackWindows 5 4 5 0x13900137026ef0000900000), c2419t⟩
theorem c2419tll_closed : every (GhostNGram.checkLocal c2419M c2419S 3) c2419tll.values = true := by
  decide +kernel
theorem c2419tlr_closed : every (GhostNGram.checkLocal c2419M c2419S 3) c2419tlr.values = true := by
  decide +kernel
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 3) c2419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 42876661357296) c2419tll c2419tlr (by decide +kernel) c2419tll_closed c2419tlr_closed
theorem c2419trl_closed : every (GhostNGram.checkLocal c2419M c2419S 3) c2419trl.values = true := by
  decide +kernel
theorem c2419trr_closed : every (GhostNGram.checkLocal c2419M c2419S 3) c2419trr.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 3) c2419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 42807939090607) c2419trl c2419trr (by decide +kernel) c2419trl_closed c2419trr_closed
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 3) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1369901296735829) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 14979159457
noncomputable def c2420t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff03303fcff03d000c0f0fc003c403f2
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2420t⟩
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420t.values = true := by
  decide +kernel
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 14979175457
noncomputable def c2421t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x33ff00fc80ff3003c400303c3f3f03d
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2421t⟩
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421t.values = true := by
  decide +kernel
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 14979183457
noncomputable def c2422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff7f03d3c3f7f0fd3fff000f1000c0f0fc3cff00ff1
noncomputable def c2422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc0ff203fcc33ff3fff7fffdfcff40ffd0fff403f2
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2422t⟩
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tl.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tr.values = true := by
  decide +kernel
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 14982247477
noncomputable def c2423tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfc30f3c3c00c3030c0f00fc
noncomputable def c2423tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8c32f0c83f2c3c4cf13ff3ffc03c7cf1
noncomputable def c2423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2423tll c2423tlr
noncomputable def c2423trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3ce3f3bfce333bcceffc8c0ef0383ce
noncomputable def c2423trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3fcfff303ffcff
noncomputable def c2423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2423trl c2423trr
noncomputable def c2423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2423tl c2423tr
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2423t⟩
theorem c2423tll_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tll.values = true := by
  decide +kernel
theorem c2423tlr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tlr.values = true := by
  decide +kernel
theorem c2423tl_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2423tll c2423tlr (by decide +kernel) c2423tll_closed c2423tlr_closed
theorem c2423trl_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423trl.values = true := by
  decide +kernel
theorem c2423trr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423trr.values = true := by
  decide +kernel
theorem c2423tr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2423trl c2423trr (by decide +kernel) c2423trl_closed c2423trr_closed
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2423tl c2423tr (by decide +kernel) c2423tl_closed c2423tr_closed
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 14985447477
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc0ff300fcbf00e0cffc00f13c3cbf0fc000c0f0fcf00c7f0f2
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 14991847477
noncomputable def c2425t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cfff30333c0cff03300fcbf00e000c0f0fc003c7c033
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2425t⟩
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425t.values = true := by
  decide +kernel
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 14998247477
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbffc03c7c323cf3f3c00c0c3cf0f3cfc
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffffceffcbc0ef3383f3
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 15020647477
noncomputable def c2427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fcfff0fcfcfefff8cff0fc80f1f0cbcfc00c3c3cfff3c3e
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2427t⟩
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  decide +kernel
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 15023847477
noncomputable def c2428t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff03303fcc03f2000c0f0fc003c7f03e
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2428t⟩
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428t.values = true := by
  decide +kernel
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 15030247477
noncomputable def c2429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccfff3ffffef0fbcfe0fcfc32fff00f1f3f0030f0f0cfc3ff03f2
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2429t⟩
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  decide +kernel
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 15036647477
noncomputable def c2430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc320fcbffc00c3c3cf3f00f1
noncomputable def c2430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccfff3ffffef3f83fe3ff83f3
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2430t⟩
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tl.values = true := by
  decide +kernel
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tr.values = true := by
  decide +kernel
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 15039847477
noncomputable def c2431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfff0fcfcfefff8cff0fc80f1f0cbcfc00c3c3cfff3c3e
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2431t⟩
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  decide +kernel
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 14979095497
noncomputable def c2432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337cfcfff00f10cf0f3c00c3c30f0f3f3c
noncomputable def c2432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff0fccff3f0cccf3f3cfff3
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2432t⟩
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tl.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tr.values = true := by
  decide +kernel
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 14979103497
noncomputable def c2433tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3c3cfcf3cf000c3c30fcc3ff0
noncomputable def c2433tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d00c40f10037c0d
noncomputable def c2433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2433tll c2433tlr
noncomputable def c2433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fffcfc3f33ffcf3f0cff3303cbccd3f37fcd0fc83f3
noncomputable def c2433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2433tl c2433tr
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2433t⟩
theorem c2433tll_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tll.values = true := by
  decide +kernel
theorem c2433tlr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tlr.values = true := by
  decide +kernel
theorem c2433tl_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2433tll c2433tlr (by decide +kernel) c2433tll_closed c2433tlr_closed
theorem c2433tr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tr.values = true := by
  decide +kernel
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2433tl c2433tr (by decide +kernel) c2433tl_closed c2433tr_closed
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 14979175497
noncomputable def c2434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c7cfc00c3c30f0f03fc
noncomputable def c2434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0fcbc330fcccff
noncomputable def c2434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2434tl c2434tr
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2434t⟩
theorem c2434tl_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tl.values = true := by
  decide +kernel
theorem c2434tr_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tr.values = true := by
  decide +kernel
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2434tl c2434tr (by decide +kernel) c2434tl_closed c2434tr_closed
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 14979183497
noncomputable def c2435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43f133f7cfdf3f3ffc00c3c30f0f00f1
noncomputable def c2435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc3f3fff43f2f0cfc3f
noncomputable def c2435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2435tl c2435tr
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2435t⟩
theorem c2435tl_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435tl.values = true := by
  decide +kernel
theorem c2435tr_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435tr.values = true := by
  decide +kernel
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2435tl c2435tr (by decide +kernel) c2435tl_closed c2435tr_closed
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 14979047537
noncomputable def c2436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fc80f10fc43f33ff3cfc0ff3c3c00c03f033f3ffc
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2436t⟩
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  decide +kernel
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 14979095557
noncomputable def c2437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f23334fcd0fcfcfcfff033c00c3c3cfcf00f1
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2437t⟩
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437t.values = true := by
  decide +kernel
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 14979103557
noncomputable def c2438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff03c8ccd3f343f203c7ffc00c7f3c00c3c3cf3f030d
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2438t⟩
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438t.values = true := by
  decide +kernel
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 14979175557
noncomputable def c2439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f233f4ffd0fcfffc03c7cfc00c3c3c0ff03f1
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2439t⟩
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  decide +kernel
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 14979183557
noncomputable def c2440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f20ff4ffd0fcc0f10fc7cfc00c3c3cfff0cfd
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2440t⟩
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  decide +kernel
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 14982247577
noncomputable def c2441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3cfc0ff33fc03f30fc00c303cf0f0cfc
noncomputable def c2441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff33383ce33c83f23fc8fce
noncomputable def c2441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2441tl c2441tr
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2441t⟩
theorem c2441tl_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441tl.values = true := by
  decide +kernel
theorem c2441tr_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441tr.values = true := by
  decide +kernel
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2441tl c2441tr (by decide +kernel) c2441tl_closed c2441tr_closed
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 14998247577
noncomputable def c2442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3f383f233383f303c7cfcfff033c00c3c3cfcf00f2
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2442t⟩
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  decide +kernel
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 15014247577
noncomputable def c2443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffccfe3ff83f3fff00f100c3c3cf3f03f2
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2443t⟩
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  decide +kernel
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 15020647577
noncomputable def c2444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccfff3ffffef3f8ffe0fcfc3ef0c83f2fff0030f0f3cfc03c4cfe
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2444t⟩
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  decide +kernel
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 15030247577
noncomputable def c2445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff33f8ffe0fcfffc03c7cfc00c3c3c0ff03f2
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2445t⟩
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  decide +kernel
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 15036647577
noncomputable def c2446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff8ffe0fcc0f10fcbcfc00c3c3cfff0cfe
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2446t⟩
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446t.values = true := by
  decide +kernel
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 15039847577
noncomputable def c2447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3ff8cfe0ff83f303c4ffcfff0cfc00c3c3cf3f03f2
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2447t⟩
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  decide +kernel
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 14979047597
noncomputable def c2448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fc83f333ffffc00c3c3cf3f00f1
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2448t⟩
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  decide +kernel
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 16259055237
noncomputable def c2449tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcb03f23cf34f0cdfc337f3cdc03c7c0cc003c7000c000c30030f0033c0f1
noncomputable def c2449tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff0ffff33fffcfff3ffffffcfcff33ffcc0ff33cfcbf3f2c3fcc33ff
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2449t⟩
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449tl.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449tr.values = true := by
  decide +kernel
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 16259055297
noncomputable def c2450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00cc03f2c0fcbc3f2c03c4f0cd000c3c00c003c7f0cd
noncomputable def c2450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffffff30cfff33ffc3fcfcff33c0cff03303fccfff3
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2450t⟩
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tl.values = true := by
  decide +kernel
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tr.values = true := by
  decide +kernel
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 16259055337
noncomputable def c2451t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30cffcf0cd0033430cd00fc8c00cf0030f030000c030300003000f1
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2451t⟩
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451t.values = true := by
  decide +kernel
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 16259055397
noncomputable def c2452t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3c0cff03303fccf0cd000c3c00c003c403f2
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2452t⟩
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452t.values = true := by
  decide +kernel
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 16259055437
noncomputable def c2453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0334f0cdc03c400cdc0337003cf00f33030000c03030000f000f1
noncomputable def c2453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fffcffcfff3fffcc33ff03fcf0ff300fcb03f2f0fcbcff3
noncomputable def c2453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2453tl c2453tr
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2453t⟩
theorem c2453tl_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tl.values = true := by
  decide +kernel
theorem c2453tr_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tr.values = true := by
  decide +kernel
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2453tl c2453tr (by decide +kernel) c2453tl_closed c2453tr_closed
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 16259055497
noncomputable def c2454t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffcf033fc0cc0ff33c33403f2000c3c03c003c73033
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2454t⟩
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 2) c2454t.values = true := by
  decide +kernel
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 16259055537
noncomputable def c2455tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0ff00ffc00ff0c0fcf03f0c3fc3ffc00ff00ffc033f0000c0f0f03cfc3c03c
noncomputable def c2455tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff03fc8ffcd00fc80ff303f3433cd3cf340ff1f3ff000f13c3343fcd
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2455t⟩
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 2) c2455tl.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 2) c2455tr.values = true := by
  decide +kernel
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 2) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 16259055577
noncomputable def c2456t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc03f203fccf0cd000c3c03c003c4f0f2
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2456t⟩
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 2) c2456t.values = true := by
  decide +kernel
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 16259063217
noncomputable def c2457tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400dc0340f100c0031c0c70f1
noncomputable def c2457tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff343cdc334ccdf3373cd
noncomputable def c2457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2457tll c2457tlr
noncomputable def c2457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffffcccff0fff3f3ffc83f3cfc8cf2f3c83f23fc8ff3
noncomputable def c2457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2457tl c2457tr
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2457t⟩
theorem c2457tll_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tll.values = true := by
  decide +kernel
theorem c2457tlr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tlr.values = true := by
  decide +kernel
theorem c2457tl_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2457tll c2457tlr (by decide +kernel) c2457tll_closed c2457tlr_closed
theorem c2457tr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tr.values = true := by
  decide +kernel
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2457tl c2457tr (by decide +kernel) c2457tl_closed c2457tr_closed
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 16278271217
noncomputable def c2458t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30cffcc00e00fc8000ef003800cd0c334f030000c03030003c4f0cd
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2458t⟩
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 2) c2458t.values = true := by
  decide +kernel
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 16294271217
noncomputable def c2459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2f0334f0cdfc33700f1003373030000c03030003c700cd
noncomputable def c2459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fffcffcfff3fffcc33ff03fcf0ff3000fb003ef00fbcff3
noncomputable def c2459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c2459tl c2459tr
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2459t⟩
theorem c2459tl_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459tl.values = true := by
  decide +kernel
theorem c2459tr_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459tr.values = true := by
  decide +kernel
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c2459tl c2459tr (by decide +kernel) c2459tl_closed c2459tr_closed
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 16310271217
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f343fcd0cf340ff13c334f3cd3ffc00ff00ffc033f0000c0f0f03cfc000f1
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3ffff3ff80ffe33ff80ff330ffbc0fe00ffbc03e00fc80ff2303fbc3fe
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 16278279217
noncomputable def c2461tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x98800361502633c3d8562c580002810000000ca040004f0f281000139e1f4000496787d80000000060009880b87b0026339e1ec0004ce787d8
noncomputable def c2461tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22c5ce739e1051739ce7862c596739e1051659ce78536596739e18b1602ce78414580b39e100125c3ed14004cf0fb454d96001678536580b39e1
noncomputable def c2461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82901541) c2461tll c2461tlr
noncomputable def c2461trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9b4e73c2e0000329d20c09b1673c2e4c5939cf0b800a4e73c2e026c02cf0b93161673c2e00000194e0800061e53824c5800170b800a1673c2e
noncomputable def c2461trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x26d39e16fc09b16785bf4c5939e16fc00a4e785bf026c02e16fd31616785bf4c58000163c004806589f0013879627c00a16785bf
noncomputable def c2461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63599747) c2461trl c2461trr
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1332998519265) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9cf059e005c4e732ce602ce787e1e500ca00140018000), (unpackWindows 6 3 5 0x9b0014026298b00048000), c2461t⟩
theorem c2461tll_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tll.values = true := by
  decide +kernel
theorem c2461tlr_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tlr.values = true := by
  decide +kernel
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82901541) c2461tll c2461tlr (by decide +kernel) c2461tll_closed c2461tlr_closed
theorem c2461trl_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461trl.values = true := by
  decide +kernel
theorem c2461trr_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461trr.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63599747) c2461trl c2461trr (by decide +kernel) c2461trl_closed c2461trr_closed
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1332998519265) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 16310279217
noncomputable def c2462tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd3c33400f1c03c430cd3cfc3f3f0000c033f0ccfc33031
noncomputable def c2462tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc8ffcdfff3403f2f3f343fcd03f370fcd33f373fcd
noncomputable def c2462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2462tll c2462tlr
noncomputable def c2462trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcfcff30ffcf3ff303fcf0ff3f0fc8c0fef03f8cff3
noncomputable def c2462trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffc33ffccffcf3ffc0ffcc3ff300ffc03f00fffc3ff
noncomputable def c2462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c2462trl c2462trr
noncomputable def c2462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2462tl c2462tr
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2462t⟩
theorem c2462tll_closed : every (GhostNGram.checkLocal c2462M c2462S 2) c2462tll.values = true := by
  decide +kernel
theorem c2462tlr_closed : every (GhostNGram.checkLocal c2462M c2462S 2) c2462tlr.values = true := by
  decide +kernel
theorem c2462tl_closed : every (GhostNGram.checkLocal c2462M c2462S 2) c2462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2462tll c2462tlr (by decide +kernel) c2462tll_closed c2462tlr_closed
theorem c2462trl_closed : every (GhostNGram.checkLocal c2462M c2462S 2) c2462trl.values = true := by
  decide +kernel
theorem c2462trr_closed : every (GhostNGram.checkLocal c2462M c2462S 2) c2462trr.values = true := by
  decide +kernel
theorem c2462tr_closed : every (GhostNGram.checkLocal c2462M c2462S 2) c2462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c2462trl c2462trr (by decide +kernel) c2462trl_closed c2462trr_closed
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 2) c2462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2462tl c2462tr (by decide +kernel) c2462tl_closed c2462tr_closed
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 16259095257
noncomputable def c2463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0370f10fc73f13c3303100c0c0c0c300f1
noncomputable def c2463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff33c83f2f334fcdff34ff2
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2463t⟩
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tl.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tr.values = true := by
  decide +kernel
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 16259095337
noncomputable def c2464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f2f337fcd0fcc0f1f034c0c00c000c3c33f0d
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2464t⟩
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  decide +kernel
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 16259095357
noncomputable def c2465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f2f337fcd0fcc00df034f0c00c0c0c03c7f0d
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2465t⟩
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465t.values = true := by
  decide +kernel
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 16259095437
noncomputable def c2466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c2466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffffcd0fc83f3f3343cdf037f0d3334fcd
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2466t⟩
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tl.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tr.values = true := by
  decide +kernel
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 16259095477
noncomputable def c2467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbcf20fc83f3ff37c0df334f3c00c0c3c03c7c32
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2467t⟩
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  decide +kernel
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 16259095537
noncomputable def c2468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccffff37f0df3343f20fc40fc03c4c3c00c03f03cf3c0d
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2468t⟩
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  decide +kernel
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 16259095557
noncomputable def c2469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcbccdff343f3fc340f1f034c3c00c03303cf00cd
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2469t⟩
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  decide +kernel
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 16259103217
noncomputable def c2470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff03cbccdff343f23c34c0df0340f100c00310037f0d
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2470t⟩
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470t.values = true := by
  decide +kernel
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 16259135257
noncomputable def c2471tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c00c0c30f0c3c0c
noncomputable def c2471tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f7c3d03c70f1c0f40fd
noncomputable def c2471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2471tll c2471tlr
noncomputable def c2471trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cfc8ff2ffcbcf23ff7ffd33c83f2
noncomputable def c2471trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff3fcfff333fc3ff
noncomputable def c2471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2471trl c2471trr
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2471t⟩
theorem c2471tll_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tll.values = true := by
  decide +kernel
theorem c2471tlr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tlr.values = true := by
  decide +kernel
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2471tll c2471tlr (by decide +kernel) c2471tll_closed c2471tlr_closed
theorem c2471trl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471trl.values = true := by
  decide +kernel
theorem c2471trr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471trr.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2471trl c2471trr (by decide +kernel) c2471trl_closed c2471trr_closed
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 16259135297
noncomputable def c2472t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cfff30333c0cff0333c3f403f2000c3f00c003c7c033
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2472t⟩
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472t.values = true := by
  decide +kernel
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 16259135337
noncomputable def c2473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c2473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffd0fc83f333f7cfd03c7c3dfcf4ffd
noncomputable def c2473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2473tl c2473tr
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2473t⟩
theorem c2473tl_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tl.values = true := by
  decide +kernel
theorem c2473tr_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tr.values = true := by
  decide +kernel
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2473tl c2473tr (by decide +kernel) c2473tl_closed c2473tr_closed
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 16259135357
noncomputable def c2474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7fcc03c4c3dffc3c0c00c3c30f3c3ccc
noncomputable def c2474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fc83f333fcffdfcf4cfdf3f7ffd
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2474t⟩
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tl.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tr.values = true := by
  decide +kernel
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 16259135437
noncomputable def c2475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcbcfdfff43f3f0f7ffc03c7c3c00c3c30f3f0cfd
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2475t⟩
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  decide +kernel
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 16259135477
noncomputable def c2476t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0ff0cffc0ff3fc0c803f23c3fff03d3c3f7f03c000c3f030003c7f0fd
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2476t⟩
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476t.values = true := by
  decide +kernel
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 16259135497
noncomputable def c2477t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff03303fccf0fd000c3f03c003c403f2
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2477t⟩
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477t.values = true := by
  decide +kernel
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 16259135537
noncomputable def c2478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fc83f333ffcfd0fc7c3d33f7ffd
noncomputable def c2478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2478tl c2478tr
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2478t⟩
theorem c2478tl_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tl.values = true := by
  decide +kernel
theorem c2478tr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tr.values = true := by
  decide +kernel
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2478tl c2478tr (by decide +kernel) c2478tl_closed c2478tr_closed
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 16259135557
noncomputable def c2479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfffff7cfd3ff43f2f0f7ffc03c7c3c00c3c30f3f0cfd
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2479t⟩
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  decide +kernel
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 16259135597
noncomputable def c2480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffc3f3fff43f233fccfd03c7c3df3f0030f0c3c3cfff3cfd
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2480t⟩
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480t.values = true := by
  decide +kernel
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 16294351217
noncomputable def c2481t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff00fcbf03e03fccf0fd000c3f030003c7f0fd
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2481t⟩
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481t.values = true := by
  decide +kernel
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 16259175237
noncomputable def c2482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f7c3d33f40f13f33fccc3c43cc3333ccc0330030003300cc3333cc
noncomputable def c2482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ffff333fc3ffcfcfff20fcf3f2fff43f23fc8ff3
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2482t⟩
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tl.values = true := by
  decide +kernel
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tr.values = true := by
  decide +kernel
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 16259175257
noncomputable def c2483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3f300f10fc4ff000c0cf00fc0ccc
noncomputable def c2483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fc83f333ff3fdc3f7cfd0ff7ffd
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2483t⟩
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tl.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tr.values = true := by
  decide +kernel
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 16259175337
noncomputable def c2484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f2f3f7ffd0fcc0f1f0f4ccc00c030c3f33f3d
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2484t⟩
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  decide +kernel
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 16259175357
noncomputable def c2485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfffff7f3df3f43f2f0f40f10fc4ccc00c00f03f3033d
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2485t⟩
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  decide +kernel
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 16259175437
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333ffffdf0f4cfdf3f43f2
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 16259175457
noncomputable def c2487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffd0fc83f303c7c3d00c0cfc3ff3cfd
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2487t⟩
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  decide +kernel
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 16259175537
noncomputable def c2488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcbcfdfff43f30fc4ffc03c4cfc00c03f00ff3c3d
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2488t⟩
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488t.values = true := by
  decide +kernel
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 16259175557
noncomputable def c2489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fc83fdfff43f3f0f40f10fc4cfc00c03f03ff3cfd
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2489t⟩
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  decide +kernel
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 16259175597
noncomputable def c2490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fc8ffdfff43f333f40f1f0f43fc00c0cfc3ff3cfd
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2490t⟩
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  decide +kernel
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 16259183217
noncomputable def c2491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f23ff7ffd0fcccfdf3f43f100c00f1f0f43fd
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2491t⟩
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  decide +kernel
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 16259199217
noncomputable def c2492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fc83f333ffcfd00c00f1f0f7ffd
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2492t⟩
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  decide +kernel
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 17542247457
noncomputable def c2493tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fc800cec03c403f2c0fc83031cc0c7003c000c0003cf00f000f1
noncomputable def c2493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fffcffcfff3fffcc33ff03fcf0ff3f0338f0cefc33bcff3
noncomputable def c2493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c2493tl c2493tr
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2493t⟩
theorem c2493tl_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tl.values = true := by
  decide +kernel
theorem c2493tr_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tr.values = true := by
  decide +kernel
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c2493tl c2493tr (by decide +kernel) c2493tl_closed c2493tr_closed
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 17558247237
noncomputable def c2494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c0c3c300f1ccc30f000c30300cc33f0
noncomputable def c2494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffff383f333ffcce0fcbc0efc383ce
noncomputable def c2494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2494tl c2494tr
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2494t⟩
theorem c2494tl_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tl.values = true := by
  decide +kernel
theorem c2494tr_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tr.values = true := by
  decide +kernel
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2494tl c2494tr (by decide +kernel) c2494tl_closed c2494tr_closed
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 17558247337
noncomputable def c2495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffffcefc3bcce0fcc0f10fc8c0c00c000c3c33c0e
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2495t⟩
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495t.values = true := by
  decide +kernel
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 17558247377
noncomputable def c2496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffffcefc3bcce0fcc3f20038f0c00c0c0c03c7c0e
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2496t⟩
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496t.values = true := by
  decide +kernel
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 17558247457
noncomputable def c2497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13fc7f3103c4cf10cf0f3c00c033030f3c31
noncomputable def c2497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcfceff383f3333bcce0fcbc0efc383ce
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2497t⟩
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tl.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tr.values = true := by
  decide +kernel
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 17558247537
noncomputable def c2498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfff33bc0efc3bfce0fc40fc03c4c3c00c03f03cf03f2
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2498t⟩
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  decide +kernel
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 17558247577
noncomputable def c2499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffff380cef3383f3f0380f10fc8c3c00c03303cf3f0e
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2499t⟩
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499t.values = true := by
  decide +kernel
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 17574247237
noncomputable def c2500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1fc3c7f0cc003c7c0f1f0033f00c000c30030f00c0f0cc
noncomputable def c2500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffc0ff30cffc3fff0cff8f3fe3cfcbf3f23c3fbf3fe
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2500t⟩
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tl.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tr.values = true := by
  decide +kernel
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 17574247257
noncomputable def c2501t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc0ff33c3fbf0fe0cffcf0f2fc3cbc031000c3f00c003c403f2
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2501t⟩
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501t.values = true := by
  decide +kernel
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 17574247297
noncomputable def c2502t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cfff30333c0cff03300fc8f0fe000c3f00c003c7c033
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2502t⟩
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502t.values = true := by
  decide +kernel
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 17574247337
noncomputable def c2503t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc03f23c3f80ff33c033f00c000c0000c0c03000f1
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2503t⟩
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503t.values = true := by
  decide +kernel
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 17574247457
noncomputable def c2504t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3c3fbf0fe03fcc00f1000c3f03cfc0c403f2
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2504t⟩
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504t.values = true := by
  decide +kernel
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 17574247497
noncomputable def c2505t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff03303fcc03f2000c3f03c003c4f0fe
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2505t⟩
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505t.values = true := by
  decide +kernel
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 17574247537
noncomputable def c2506tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffc3fff0f3fcfcff00ffc3c3f3f0fc000c00ff0fc0f033fc
noncomputable def c2506tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcfffe03fcc33ff03fc8f0fe003c40ff100fc8f3fe
noncomputable def c2506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2506tl c2506tr
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2506t⟩
theorem c2506tl_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tl.values = true := by
  decide +kernel
theorem c2506tr_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tr.values = true := by
  decide +kernel
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2506tl c2506tr (by decide +kernel) c2506tl_closed c2506tr_closed
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 17574247577
noncomputable def c2507t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x33ff3c3f80ff3003c40030fc0f003f2
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2507t⟩
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507t.values = true := by
  decide +kernel
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 17590247237
noncomputable def c2508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc80f13f33fccc3c43cc3333ccc0330030003300cc3333cc
noncomputable def c2508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ffff333fc3ffcfcfffe0fcfcfef0f8cfe3ff8ff3
noncomputable def c2508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2508tl c2508tr
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2508t⟩
theorem c2508tl_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tl.values = true := by
  decide +kernel
theorem c2508tr_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tr.values = true := by
  decide +kernel
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2508tl c2508tr (by decide +kernel) c2508tl_closed c2508tr_closed
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 17590247337
noncomputable def c2509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffefcfbcfe0fcc0f10fc8ccc00c030c3f33c3e
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2509t⟩
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  decide +kernel
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 17590247377
noncomputable def c2510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfff3f833efcfbffe0fc80f10fc4ccc00c00f03f33c3e
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2510t⟩
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  decide +kernel
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 17590247537
noncomputable def c2511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbc3ef3f83f30fc4ffc03c4cfc00c03f00ff03f2
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2511t⟩
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  decide +kernel
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 17590247577
noncomputable def c2512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83f30fc80f10fc4cfc00c03f03ff3c3e
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2512t⟩
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  decide +kernel
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 21379079257
noncomputable def c2513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff00fc3f20fcc0ff03340f10fc43f000c00f00f303cd
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2513t⟩
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  decide +kernel
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 21379135257
noncomputable def c2514tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf1cff30c03103f3033ccccf303fcc0c3333ff0cc0300ff0000c330300ffc330cc
noncomputable def c2514tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff30ffc33ff03fcc03f203fc803ff0c3c80ffd33ff403fd300f4c0fd30ff730f2
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2514t⟩
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514tl.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514tr.values = true := by
  decide +kernel
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 21391847277
noncomputable def c2515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff00fc3ce0fcc0ff0fc80f10fc43f000c00f00f300ce
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2515t⟩
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  decide +kernel
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 21420647277
noncomputable def c2516tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff300fccc3f30cfcc30f3033cc000c003ccc0f3333cc
noncomputable def c2516tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303ec0fc8c3f20c0fbf032003c700f13c0c803f2
noncomputable def c2516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c2516tll c2516tlr
noncomputable def c2516trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ffb03fe30ff830fe003fb00fe303fb30fe
noncomputable def c2516trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3ff3c3fc33ffccffc30ff33fcc3ff3cffcf30ff
noncomputable def c2516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c2516trl c2516trr
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2516t⟩
theorem c2516tll_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tll.values = true := by
  decide +kernel
theorem c2516tlr_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tlr.values = true := by
  decide +kernel
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c2516tll c2516tlr (by decide +kernel) c2516tll_closed c2516tlr_closed
theorem c2516trl_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516trl.values = true := by
  decide +kernel
theorem c2516trr_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516trr.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c2516trl c2516trr (by decide +kernel) c2516trl_closed c2516trr_closed
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 21379047397
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303c43f10fc83cc00c00f03330fcc
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc33f0fccff3f0fff3f
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 21379063437
noncomputable def c2518tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c4f3fcfcff00ffc3c3f3f0fc000c3f030fc0f033fc
noncomputable def c2518tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffff3f303fcff0fff03c803f2f0034f0cdfc334f3f3
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2518t⟩
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tl.values = true := by
  decide +kernel
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tr.values = true := by
  decide +kernel
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 21379079437
noncomputable def c2519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f10ff0cfcf3f0ffcffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c2519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffcfff33fc0ffc3fc3ff0fcffcd0fc83cd3337ccd3f3703f
noncomputable def c2519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2519tl c2519tr
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2519t⟩
theorem c2519tl_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tl.values = true := by
  decide +kernel
theorem c2519tr_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tr.values = true := by
  decide +kernel
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2519tl c2519tr (by decide +kernel) c2519tl_closed c2519tr_closed
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 21379095437
noncomputable def c2520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c2520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f23f37fcd0fccccdf337ffc0ff0ffc03c43cd
noncomputable def c2520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2520tl c2520tr
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2520t⟩
theorem c2520tl_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tl.values = true := by
  decide +kernel
theorem c2520tr_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tr.values = true := by
  decide +kernel
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2520tl c2520tr (by decide +kernel) c2520tl_closed c2520tr_closed
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 21379103437
noncomputable def c2521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc40f13ff3cfc0ff3ffcfcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c2521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcbfcd03c83f3f337f0d333430d3037c0d3c34fcd
noncomputable def c2521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2521tl c2521tr
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2521t⟩
theorem c2521tl_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tl.values = true := by
  decide +kernel
theorem c2521tr_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tr.values = true := by
  decide +kernel
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2521tl c2521tr (by decide +kernel) c2521tl_closed c2521tr_closed
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 21379119437
noncomputable def c2522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c2522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfc3f30cfff3fff37ccd3f343f1fff00f133343f2
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2522t⟩
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tl.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tr.values = true := by
  decide +kernel
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 21379175437
noncomputable def c2523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfff3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2523t⟩
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  decide +kernel
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 21379183437
noncomputable def c2524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c2524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fc83f333fcffd33f7cfd0ff7ffd
noncomputable def c2524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2524tl c2524tr
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2524t⟩
theorem c2524tl_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tl.values = true := by
  decide +kernel
theorem c2524tr_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tr.values = true := by
  decide +kernel
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2524tl c2524tr (by decide +kernel) c2524tl_closed c2524tr_closed
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 21379199437
noncomputable def c2525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3ffc3f20fc4cfdf3f43f3
noncomputable def c2525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2525tl c2525tr
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2525t⟩
theorem c2525tl_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tl.values = true := by
  decide +kernel
theorem c2525tr_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tr.values = true := by
  decide +kernel
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2525tl c2525tr (by decide +kernel) c2525tl_closed c2525tr_closed
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
